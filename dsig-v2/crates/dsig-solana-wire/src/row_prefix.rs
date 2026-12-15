//! Quarter JSP2 DRGF1 replay and row reduction. The application must pin
//! the statement (or its spend digest) and schedule independently. This
//! module checks framing and derives the Fiat–Shamir tape. The hidden
//! equations and bank are a separate reduction over that tape.
//!
//! Once the bank is sealed only the proof tail starting at byte 23344 is live.
//! The wire uses the polynomial basis throughout, including on hashing.
//! The arithmetic bank coefficients and cached terminal inputs stay in the Solana tower.

use crate::field::{Ext5, SlabExt};
use crate::keccak::Keccak256Oracle;
use crate::row_tree::suffix::{Boundary, Schedule, tower_element, tower_word, wire_word};

pub const FRAMES_BYTES: usize = 264 * 64;
pub const SCRATCH_BYTES: usize = crate::row_stage::WORK;
pub(crate) const OPEN_START: usize = 16 * 40;
const BIND_LEN: usize = 142_312;
const POINT_BYTES: usize = 21 * 64;
pub const SUFFIX_OFFSET: usize = 25_952;
const BANK_BYTES: usize = crate::row_stage::BANK_OUTPUT;
const META: usize = BIND_LEN + POINT_BYTES;
const COINS: usize = META + 8;
const CLAIM: usize = COINS + 144;
const POINT: usize = 243 * 64;
const ROOT: usize = CLAIM + 40;
const _: () = assert!(ROOT + 48 <= SCRATCH_BYTES && POINT + POINT_BYTES == FRAMES_BYTES);

pub struct PrefixResult {
    pub boundary: Boundary,
    pub point: [Ext5; 14],
    pub eta: Ext5,
    pub alpha: Ext5,
    pub suffix_offset: usize,
}

/// Closed form of the pinned JSP2 descriptor. State 0 is input, state
/// 4 (2 for the last six ports) is output. The other states are checkpoints.
/// The capacity of a continuing sponge comes from the previous output.
#[inline(always)]
pub fn port_word(port: usize, state: usize, word: usize) -> usize {
    let base = 860 + port * 42 + port.min(42) * 25;
    let extra = 3926 + port * 25 + port.min(42) * 25;
    let start = match state {
        0 if word < 17 => base,
        0 if matches!(port, 1 | 19 | 37 | 39 | 41) => base - 25,
        0 => return 859,
        1 => extra,
        2 => base + 17,
        3 => extra + 25,
        4 => base + 42,
        _ => unreachable!(),
    };
    start + word
}
use crate::row_vault::{CIRCUIT, VK};
fn tier(schedule: Schedule) -> u8 {
    match schedule {
        Schedule::Everyday80 => 0,
        Schedule::Standard128 => 1,
    }
}

fn validate(h: &impl Keccak256Oracle, schedule: Schedule, s: &[u8], p: &[u8]) -> Option<()> {
    let tag = match schedule {
        Schedule::Everyday80 => b"JSPER42\0",
        Schedule::Standard128 => b"JSPQR56\0",
    };
    if s.len() != 509
        || &s[..35] != b"dsig-slab/slab-circuit/statement/v1"
        || s[35..85] != CIRCUIT
        || s[85..89] != 44u32.to_le_bytes()
        || s[441..445] != 64u32.to_le_bytes()
        || s[445..477] != VK
        || p.len() < SUFFIX_OFFSET + 8
        || p.len() > 96200
        || p.len() % 8 != 0
        || &p[..8] != tag
        || &p[21672..21680] != b"ZKU1\0\0\0\0"
    {
        return None;
    }
    let io = &s[89..441];
    if io[256..272] != [0; 16]
        || io[288..300] != [0; 12]
        || h.keccak256_slices(&[
            b"DRGPOOL5/EVM/SPEND/v1",
            &io[..256],
            &io[272..288],
            &io[300..],
        ]) != s[477..]
    {
        return None;
    }
    // Reject alternative length words even where the transcript reads
    // only the adjacent field elements. The suffix has its own parser.
    for (at, expected) in [
        (8, 3864u64),
        (16, 18),
        (24, 3),
        (3880, 1),
        (4008, 1616),
        (4016, 1),
        (4024, 19),
        (5632, 0),
        (5640, 15296),
        (5648, 13696),
        (5656, 5),
        (5664, 6),
        (19352, 0),
        (19360, 1),
        (19368, 19),
        (19376, 2),
        (20944, 6),
        (21680, tier(schedule) as u64),
        (21736, 20),
        (23384, 1),
        (SUFFIX_OFFSET, 5),
    ] {
        if p[at..at + 8] != expected.to_le_bytes() {
            return None;
        }
    }
    Some(())
}

struct Payload<'a> {
    buf: &'a mut [u8],
    pos: usize,
}
impl Payload<'_> {
    fn raw(&mut self, b: &[u8]) {
        self.buf[self.pos..self.pos + b.len()].copy_from_slice(b);
        self.pos += b.len();
    }
    fn word(&mut self, w: u64) {
        self.raw(&w.to_le_bytes());
    }
    fn words(&mut self, ws: &[u64]) {
        for &w in ws {
            self.word(w);
        }
    }
    fn header(&mut self, s: &[u8]) {
        self.word(s.len() as u64);
        self.raw(s);
        self.raw(&[0; 8][..(8 - s.len() % 8) % 8]);
    }
}

#[inline(never)]
fn initial(schedule: Schedule, s: &[u8], proof: &[u8], buf: &mut [u8]) {
    let mut p = Payload { buf, pos: 0 };
    p.raw(b"dsig/w1\0");
    match schedule {
        Schedule::Everyday80 => {
            p.header(b"DRGPOOL5/EVM/PORTS/d16/quarter/row-lab/novel-456/q42");
            p.header(b"dsig-spine/zk/pcs/quarter-row-lab/novel-456/q42");
        }
        Schedule::Standard128 => {
            p.header(b"DRGPOOL5/EVM/PORTS/d16/quarter/row-lab/novel-456/q56");
            p.header(b"dsig-spine/zk/pcs/quarter-row-lab/novel-456/q56");
        }
    }
    let tier = tier(schedule) as u64;
    p.header(b"dsig-spine/zk/pcs/uniform/v1");
    p.raw(b"binpcs/4");
    p.words(&[
        20,
        9,
        40 + 18 * tier,
        tier,
        18,
        8,
        0,
        8388608,
        1,
        6,
        16,
        6,
        578,
        3,
        1,
        1,
        98,
        1,
        1,
        39,
        1,
        1,
        398,
        19,
        1,
    ]);
    p.header(b"words");
    p.words(&[19, 0, 1, 1, 13, 6176, 0, 509]);
    p.raw(s);
    p.raw(&[0; 3]);
    p.word(tier);
    p.raw(&proof[21688..21736]);
    p.words(&[0, 0]);
}

#[inline(never)]
fn ports(buf: &mut [u8], proof: &[u8]) {
    let mut p = Payload { buf, pos: 0 };
    p.raw(&proof[5592..5632]);
    p.words(&[2, 3, 1, 0, 0, 19, 48]);
    for port in 0..48 {
        let n = if port < 42 { 4 } else { 2 };
        for state in [0, n] {
            for j in 0..25 {
                p.word(port_word(port, state, j) as u64);
            }
        }
        p.word((n - 1) as u64);
        for state in 1..n {
            for j in 0..25 {
                p.word(port_word(port, state, j) as u64);
            }
        }
    }
    p.words(&[5, 6]);
    p.header(b"dsig-spine/keccak-in-place");
}

struct Tape<'a, H> {
    h: &'a H,
    frames: &'a mut [u8],
    frame: [u8; 72],
    cursor: usize,
}

impl<H: Keccak256Oracle> Tape<'_, H> {
    #[inline(never)]
    fn draw(&mut self, used: u8, payload: &[u8]) {
        self.frame[2] = used;
        self.frame[0] = 4;
        let lo = self.h.keccak256_slices(&[&self.frame, payload]);
        self.frame[0] = 5;
        let hi = self.h.keccak256_slices(&[&self.frame, payload]);
        self.frame[8..40].copy_from_slice(&lo);
        self.frame[40..].copy_from_slice(&hi);
        self.frames[self.cursor..self.cursor + 64].copy_from_slice(&self.frame[8..]);
        self.cursor += 64;
    }
    fn squeeze(&mut self, n: usize) {
        for _ in 0..n {
            self.draw(8, &[]);
        }
    }
    fn batch(&mut self, p: &[u8], start: usize, size: usize, n: usize) {
        for b in p[start..start + size * n].chunks_exact(size) {
            self.draw(5, b);
        }
    }
}

/// Run once before the bank check. The first FRAMES_BYTES of scratch
/// are the 264 successive pairs of 32-byte transcript digests.
#[inline(never)]
pub fn replay(
    h: &impl Keccak256Oracle,
    schedule: Schedule,
    statement: &[u8],
    proof: &[u8],
    scratch: &mut [u8],
) -> Option<()> {
    validate(h, schedule, statement, proof)?;
    let scratch = scratch.get_mut(..SCRATCH_BYTES)?;
    scratch[META] = 0;
    let (frames, buf) = scratch.split_at_mut(FRAMES_BYTES);
    let mut t = Tape {
        h,
        frames,
        cursor: 0,
        frame: [0; 72],
    };
    t.frame[..8].copy_from_slice(b"\x04\0\0DRGF1");
    initial(schedule, statement, proof, buf);
    t.draw(0, &buf[..1040]);
    t.squeeze(11);
    t.draw(2, &proof[32..152]);
    t.batch(proof, 152, 120, 18);
    t.batch(proof, 2320, 80, 19);
    buf[..40].copy_from_slice(&proof[3840..3880]);
    buf[40..120].copy_from_slice(&proof[3888..3968]);
    t.draw(5, &buf[..120]);
    let mut p = Payload { buf, pos: 0 };
    p.raw(&proof[3968..4008]);
    p.words(&[1, 448, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 44]);
    p.raw(&statement[89..441]);
    t.draw(5, &buf[..504]);
    t.squeeze(7);
    t.draw(4, &proof[4032..4152]);
    t.batch(proof, 4152, 80, 18);
    ports(buf, proof);
    t.draw(5, &buf[..46_136]);
    t.squeeze(11);
    t.draw(7, &proof[5672..5912]);
    t.batch(proof, 5912, 80, 7);
    for i in 0..6 {
        t.batch(proof, 6472 + 2080 * i, 120, 12);
        t.batch(proof, 7912 + 2080 * i, 80, if i == 5 { 11 } else { 8 });
    }
    t.draw(5, &proof[19192..19352]);
    t.batch(proof, 19384, 80, 19);
    buf[..40].copy_from_slice(&proof[20904..20944]);
    buf[40..520].copy_from_slice(&proof[20952..21432]);
    t.draw(5, &buf[..520]);
    let mut p = Payload { buf, pos: 0 };
    p.raw(&proof[21432..21672]);
    p.word(3);
    for offset in [3840, 5592, 20904] {
        p.raw(&proof[offset..offset + 40]);
    }
    t.draw(5, &buf[..368]);
    t.batch(proof, 21744, 80, 20);
    t.draw(5, &proof[23344..23384]);
    if t.cursor != FRAMES_BYTES {
        return None;
    }
    // The lane equation needs only the replayed draws and public messages.
    // Reject inconsistent openings before committing to the bank cranks.
    check_lanes(frames, proof, buf)?;
    // Preserve the only live data in the consumed portion of the proof.
    scratch[ROOT..ROOT + 48].copy_from_slice(&proof[21688..21736]);
    scratch[META + 1] = tier(schedule);
    scratch[META] = 1;
    Some(())
}

#[inline]
fn lift(buf: &[u8], at: usize) -> Ext5 {
    tower_element(buf[at..at + 40].try_into().unwrap())
}

/// Expand the 578 slot coefficients into the canonical 2,890 indexed
/// terms. Each successive weight within a slot is multiplied by Y in
/// the common Y^5+Y^2+1 basis, so no basis conversion is needed here.
#[inline(never)]
fn expand(
    schedule: Schedule,
    frames: &[u8],
    proof: &[u8],
    bank: &[u8],
    buf: &mut [u8],
) -> Option<()> {
    let mut p = Payload { buf, pos: 0 };
    p.raw(b"\x04\0\x05DRGF1");
    p.raw(&frames[POINT_BYTES - 64..]);
    p.header(match schedule {
        Schedule::Everyday80 => b"Quarter/row/32x456/novel/42/18/eta/72/keccak-pair-384/addr10",
        Schedule::Standard128 => b"Quarter/row/32x456/novel/56/18/eta/72/keccak-pair-384/addr10",
    });
    for i in 0..20 {
        p.raw(&frames[i * 64..i * 64 + 40]);
    }
    p.raw(&proof[23344..23384]);
    p.raw(&bank[..40]);
    p.word(2890);
    let mut idx = 64u64;
    for coeff in bank[40..].chunks_exact(40) {
        let mut v = Ext5(Ext5::read_le(coeff, 0).0.map(wire_word));
        if v.is_zero() {
            return None;
        }
        for _ in 0..5 {
            p.word(idx);
            v.write_le(p.buf, p.pos);
            p.pos += 40;
            let [a, b, c, d, e] = v.0;
            v = Ext5([e, a, b ^ e, c, d]);
            idx += 1;
            if idx & 255 == 0 {
                idx += 64;
            }
        }
    }
    p.raw(&proof[23392..SUFFIX_OFFSET]);
    (p.pos == BIND_LEN).then_some(())
}

/// Eta consumes 5 words. Alpha crosses the frame boundary (3+2).
/// Retain both 64-byte outputs consecutively for the next phase.
#[inline(never)]
fn coins(h: &impl Keccak256Oracle, buf: &mut [u8], out: &mut [u8]) {
    let lo = h.keccak256(buf);
    buf[0] = 5;
    let hi = h.keccak256(buf);
    out[..32].copy_from_slice(&lo);
    out[32..64].copy_from_slice(&hi);
    let mut frame = [0; 72];
    frame[..8].copy_from_slice(b"\x04\0\x08DRGF1");
    frame[8..].copy_from_slice(&out[..64]);
    out[64..96].copy_from_slice(&h.keccak256(&frame));
    frame[0] = 5;
    out[96..128].copy_from_slice(&h.keccak256(&frame));
}

/// Fold the lane answers by the low six challenge coordinates.
#[inline(never)]
fn check_lanes(frames: &[u8], proof: &[u8], work: &mut [u8]) -> Option<()> {
    for i in 0..64 {
        lift(proof, 23392 + i * 40).write_le(work, i * 40);
    }
    for k in 0..6 {
        let r = lift(frames, POINT + k * 64).pre_mul();
        for j in 0..(32 >> k) {
            let a = Ext5::read_le(work, 80 * j);
            let b = Ext5::read_le(work, 80 * j + 40);
            (a ^ Ext5::pre_mul_apply(&r, a ^ b)).write_le(work, 40 * j);
        }
    }
    (Ext5::read_le(work, 0) == lift(proof, 23344)).then_some(())
}

/// After exchanging the two binary sums, each wire lane i contributes
/// X^i * phi(lane). Horner in X uses the wire reduction 0x1b. Across
/// limbs the stride is alpha^64, with ordinary tower arithmetic there.
#[inline(never)]
fn scalar(proof: &[u8], bank: &[u8], eta: Ext5, alpha: Ext5, table: &mut [u8]) -> Ext5 {
    use crate::row_scalar::{phi_limb, phi_table};
    phi_table(table, alpha);
    let mut acc = Ext5::ZERO;
    let stride = Ext5::read_le(table, 256 * 40);
    for limb in (0..5).rev() {
        let mut sums = Ext5::ZERO;
        for lane in (0..64).rev() {
            let start = 23392 + 40 * lane + 8 * limb;
            let word = u64::from_le_bytes(proof[start..start + 8].try_into().unwrap());
            sums = Ext5(
                sums.0
                    .map(|x| (x << 1) ^ (0x1b & 0u64.wrapping_sub(x >> 63))),
            ) ^ phi_limb(table, word);
        }
        acc = acc * stride ^ Ext5(sums.0.map(tower_word));
    }
    acc ^ (eta * lift(bank, 0))
}

/// Call after the hidden checker has derived the bank value and 578
/// coefficients. The residual is in polynomial basis, coefficients stay
/// in tower basis for the terminal dot. Only the hash uses wire coordinates.
/// A completed prefix alone does not verify the opening.
#[inline(never)]
pub fn step(
    h: &impl Keccak256Oracle,
    schedule: Schedule,
    statement: &[u8],
    proof: &[u8],
    bank: &[u8],
    scratch: &mut [u8],
) -> Option<bool> {
    let scratch = scratch.get_mut(..SCRATCH_BYTES)?;
    if statement.len() != 509
        || proof.len() < SUFFIX_OFFSET
        || bank.len() != BANK_BYTES
        || scratch[META + 1] != tier(schedule)
    {
        return None;
    }
    match scratch[META] {
        1 => {
            // Preserve the final point and chain. All other challenges
            // are dead, so the contiguous Keccak preimage can start at 0.
            scratch.copy_within(POINT..FRAMES_BYTES, BIND_LEN);
            let (buf, tmp) = scratch.split_at_mut(BIND_LEN);
            let (point, meta) = tmp.split_at_mut(POINT_BYTES);
            expand(schedule, point, proof, bank, buf)?;
            coins(h, buf, &mut meta[COINS - META..]);
            scratch[META] = 2;
            Some(false)
        }
        2 => {
            // The transcript tape is dead after binding. Cache the sixteen
            // terminal inputs once, leaving the hash preimage reusable.
            for i in 0..14 {
                lift(scratch, BIND_LEN + (6 + i) * 64).write_le(scratch, i * 40);
            }
            lift(scratch, COINS).write_le(scratch, 14 * 40);
            lift(scratch, COINS + 40).write_le(scratch, 15 * 40);
            // The preimage is dead. Write the shared 64-power map at
            // its final address, beyond the opening's temporary region.
            const MAP: usize = OPEN_START
                + crate::row_tree::suffix::SCRATCH_BYTES
                + crate::row_scalar::MAP_OFFSET;
            const END: usize = MAP + crate::row_scalar::MAP_BYTES;
            const {
                assert!(END <= META);
            }
            let sigma = scalar(
                proof,
                bank,
                Ext5::read_le(scratch, 14 * 40),
                Ext5::read_le(scratch, 15 * 40),
                &mut scratch[MAP..END],
            );
            sigma.write_le(scratch, CLAIM);
            scratch[META] = 3;
            Some(true)
        }
        _ => None,
    }
}

/// Read the derived inputs for row sumcheck and the terminal contraction.
#[inline(never)]
pub fn result(schedule: Schedule, proof: &[u8], scratch: &[u8]) -> Option<PrefixResult> {
    if proof.len() < SUFFIX_OFFSET || scratch.len() < SCRATCH_BYTES || scratch[META] != 3 || scratch[META + 1] != tier(schedule) {
        return None;
    }
    Some(PrefixResult {
        boundary: Boundary {
            schedule,
            root: scratch[ROOT..ROOT + 48].try_into().ok()?,
            prior_chain: scratch[COINS + 64..COINS + 128].try_into().ok()?,
            scalar: Ext5::read_le(scratch, CLAIM),
        },
        point: core::array::from_fn(|i| Ext5::read_le(scratch, i * 40)),
        eta: Ext5::read_le(scratch, 14 * 40),
        alpha: Ext5::read_le(scratch, 15 * 40),
        suffix_offset: SUFFIX_OFFSET,
    })
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use crate::keccak::HostKeccak256;
    use std::{env, format, fs, path::PathBuf, vec};

    #[test]
    fn exact_checkpoint_addresses() {
        // Independent DRGF1 trace over the pinned Lean descriptor,
        // excluding the proof-dependent frame header and final value.
        let mut payload = vec![0xff; 46136];
        ports(&mut payload, &[0; 5632]);
        assert_eq!(
            HostKeccak256.keccak256(&payload[96..46080]),
            [
                0x84, 0xe7, 0x8d, 0xf4, 0xf2, 0x4c, 0xff, 0xa7, 0xdb, 0x57, 0xf3, 0xdb, 0x1f, 0x6e,
                0xca, 0x5a, 0x3b, 0xca, 0x6f, 0x6f, 0xba, 0x2f, 0x7b, 0x82, 0xe1, 0xf8, 0x35, 0xaa,
                0x38, 0x6a, 0xbd, 0xd0
            ]
        );
    }

    #[test]
    #[ignore = "set ROW_FIXTURES to the Rust trace export directory"]
    fn same_tape_and_scalar_as_native() {
        let dir = PathBuf::from(env::var_os("ROW_FIXTURES").unwrap());
        let load = |k: &str| fs::read(dir.join(format!("row-{k}.bin"))).unwrap();
        let statement = load("statement");
        let mut proof = load("proof");
        let (schedule, other) = if proof.starts_with(b"JSPER42") {
            (Schedule::Everyday80, Schedule::Standard128)
        } else {
            (Schedule::Standard128, Schedule::Everyday80)
        };
        let h = HostKeccak256;
        let mut scratch = vec![0xAA; SCRATCH_BYTES];
        assert!(replay(&h, other, &statement, &proof, &mut scratch).is_none());
        for offset in [
            0,
            8,
            16,
            24,
            3880,
            4008,
            4016,
            4024,
            5632,
            5640,
            5648,
            5656,
            5664,
            19352,
            19360,
            19368,
            19376,
            20944,
            21672,
            21680,
            21736,
            23384,
            SUFFIX_OFFSET,
        ] {
            proof[offset] ^= 1;
            assert!(replay(&h, schedule, &statement, &proof, &mut scratch).is_none());
            proof[offset] ^= 1;
        }
        for offset in [0, 35, 85, 89, 345, 377, 441, 445, 477] {
            let mut bad = statement.clone();
            bad[offset] ^= 1;
            assert!(replay(&h, schedule, &bad, &proof, &mut scratch).is_none());
        }
        replay(&h, schedule, &statement, &proof, &mut scratch).unwrap();
        let mut trace = &load("trace")[..];
        for (i, expected) in scratch[..FRAMES_BYTES].chunks_exact(64).enumerate() {
            let n = u32::from_le_bytes(trace[..4].try_into().unwrap()) as usize;
            let mut t = trace[4..4 + n].to_vec();
            trace = &trace[4 + n..];
            let lo = h.keccak256(&t);
            t[0] = 5;
            let hi = h.keccak256(&t);
            assert_eq!([lo, hi].concat(), expected, "frame {i}");
        }
        assert!(trace.is_empty());
        // Diagnostic bank only. Production derives these 579 values in the bank checker.
        let bind = load("bind");
        let mut bank = bind[984..1024].to_vec();
        for i in 0..578 {
            let off = 1040 + i * 240;
            bank.extend_from_slice(&lift(&bind, off).to_bytes());
        }
        let mut bad = bank.clone();
        bad[40..80].fill(0);
        assert!(step(&h, schedule, &statement, &proof, &bad, &mut scratch).is_none());
        assert!(result(schedule, &proof, &scratch).is_none());
        while !step(&h, schedule, &statement, &proof, &bank, &mut scratch).unwrap() {}
        let res = result(schedule, &proof, &scratch).unwrap();
        assert_eq!(&res.boundary.prior_chain, &load("fs")[8..72]);
        assert_eq!(res.boundary.scalar, lift(&load("scalar"), 0));
        assert_eq!(&res.boundary.root, &load("tree")[..48]);
        proof[23392] ^= 1;
        assert!(replay(&h, schedule, &statement, &proof, &mut scratch).is_none());
        assert!(result(schedule, &proof, &scratch).is_none());
    }
}

//! Shared hiding width-16 `Poseidon2` segment commitments (`zkSegmentCommit` in
//! `Dsig.ZkStripe.CallTree`) and circuit column builders for `tok`/`sec`, `acc_bnd`, and `perm`.
//!
//! Every private segment (credentials and redacted JSON spans) is packed in base `257`
//! (`b + 1` per byte, `7` bytes per `Fp` limb; `257^7 < p61`, injective across all byte lists
//! and lengths by `zkPackSegmentLimbs_inj`), then absorbed in 8-limb (`56`-byte) blocks through
//! width-16 `Poseidon2` initialized with 4 blinding salt limbs (`244` bits). Both Hop 1
//! (`zkstripe_json`) and Hop 3 (`zkstripe_exfil`) enforce this commitment in-circuit via
//! `zkSegmentBinding_sound`.

use std::sync::OnceLock;

use dsig_dark_coord::{POSEIDON2_SBOXES, poseidon2_permute, poseidon2_permute_traced};
use dsig_field::Fp;
use dsig_piop::{PublicInputs, Witness, WitnessError};

/// Bytes packed per `Fp` limb (`zkSegChunkWidth`).
pub const SEG_CHUNK_WIDTH: usize = 7;
/// Packing radix (`zkSegBase`): byte `b < 256` encodes as `b + 1 in [1, 256]`.
pub const SEG_BASE: u64 = 257;
/// Log row count of the shared `perm` table (`zkSegPermLogRows`).
pub const PERM_LOG_ROWS: usize = 5;
/// Row count of the shared `perm` table (`32` blocks).
pub const PERM_ROWS: usize = 1 << PERM_LOG_ROWS;

/// 4-limb (`244`-bit) hiding `Poseidon2` commitment to a private segment.
pub type WordCommitment = [Fp; 4];
/// 4-limb (`244`-bit) blinding salt sampled per private segment.
pub type WordSalt = [Fp; 4];

/// Public layout of one committed private segment span inside a byte table (`tok` or `sec`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommitSpan {
    pub start: usize,
    pub len: usize,
    pub commitment: WordCommitment,
}

/// Number of 7-byte limbs for a segment of length `len` (`zkSegNumLimbs`).
pub fn num_limbs(len: usize) -> usize {
    len.div_ceil(SEG_CHUNK_WIDTH)
}

/// Number of 8-limb (`56`-byte) `Poseidon2` blocks for a segment of length `len` (`zkSegNumBlocks`).
pub fn num_blocks(len: usize) -> usize {
    num_limbs(len).div_ceil(8)
}

/// Horner base-`257` packing of a chunk of up to 7 bytes (`zkPackChunk`).
pub fn pack_chunk(bytes: &[u8]) -> Fp {
    debug_assert!(bytes.len() <= SEG_CHUNK_WIDTH);
    let mut acc = 0u64;
    for &b in bytes {
        acc = acc * SEG_BASE + (b as u64 + 1);
    }
    Fp::new(acc)
}

/// All packed `Fp` limbs of a byte slice (`zkPackSegmentLimbs`).
pub fn pack_segment_limbs(bytes: &[u8]) -> Vec<Fp> {
    bytes.chunks(SEG_CHUNK_WIDTH).map(pack_chunk).collect()
}

/// Width-16 `Poseidon2` 12-to-4 compression with 4 capacity zeros (`zkPoseidon2Compress`).
pub fn poseidon2_compress(input: [Fp; 12]) -> WordCommitment {
    let mut s = [Fp::ZERO; 16];
    s[..12].copy_from_slice(&input);
    poseidon2_permute(&mut s);
    [s[0], s[1], s[2], s[3]]
}

/// Hiding + binding width-16 `Poseidon2` commitment to `bytes` blinded by `salt` (`zkSegmentCommit`).
pub fn segment_commit(bytes: &[u8], salt: &WordSalt) -> WordCommitment {
    let limbs = pack_segment_limbs(bytes);
    let blocks = num_blocks(bytes.len());
    let mut chain = *salt;
    for b in 0..blocks {
        let mut input = [Fp::ZERO; 12];
        for lane in 0..8 {
            if let Some(&limb) = limbs.get(8 * b + lane) {
                input[lane] = limb;
            }
        }
        input[8..12].copy_from_slice(&chain);
        chain = poseidon2_compress(input);
    }
    chain
}

/// Names of the 150 S-box witness columns in application order (`Guardrail.sboxSchedule`).
pub fn sbox_columns() -> &'static [String] {
    static NAMES: OnceLock<Vec<String>> = OnceLock::new();
    NAMES.get_or_init(|| {
        let mut out = Vec::with_capacity(POSEIDON2_SBOXES);
        let full = |tag: &str, out: &mut Vec<String>| {
            for r in 0..4 {
                for i in 0..16 {
                    let mut s = String::from(tag);
                    s.push_str(&r.to_string());
                    s.push('_');
                    s.push_str(&i.to_string());
                    out.push(s);
                }
            }
        };
        full("f", &mut out);
        for r in 0..22 {
            let mut s = String::from("p");
            s.push_str(&r.to_string());
            out.push(s);
        }
        full("g", &mut out);
        out
    })
}

fn indexed(prefix: &str, i: usize) -> String {
    let mut s = String::with_capacity(prefix.len() + 4);
    s.push_str(prefix);
    s.push('_');
    s.push_str(&i.to_string());
    s
}

fn h_name(k: usize) -> String {
    let mut s = String::with_capacity(2);
    s.push('h');
    s.push_str(&k.to_string());
    s
}

/// Public commitment-layout columns shared by Hop 1 (`tok` + `perm`) and Hop 3 (`sec` + `perm`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitPublicCols {
    pub is_cstart: Vec<Fp>,
    pub is_cend: Vec<Fp>,
    pub seg_blk: Vec<Fp>,
    pub seg_lane: Vec<Fp>,
    pub is_last_blk: Vec<Fp>,
    pub is_chain_src: Vec<Fp>,
    pub is_chain_dst: Vec<Fp>,
    pub pop_in: [Vec<Fp>; 8],
    pub pad_in: [Vec<Fp>; 8],
    pub h: [Vec<Fp>; 4],
    pub total_blocks: usize,
}

impl CommitPublicCols {
    /// Build public layout columns for `spans` inside a byte table of `byte_rows` rows.
    /// Returns `None` if any span is empty, out of bounds, or exceeds `PERM_ROWS` blocks.
    pub fn build(byte_rows: usize, spans: &[CommitSpan]) -> Option<Self> {
        let mut is_cstart = vec![Fp::ZERO; byte_rows];
        let mut is_cend = vec![Fp::ZERO; byte_rows];
        let mut seg_blk = vec![Fp::ZERO; byte_rows];
        let mut seg_lane = vec![Fp::ZERO; byte_rows];
        let mut is_last_blk = vec![Fp::ZERO; PERM_ROWS];
        let mut is_chain_src = vec![Fp::ZERO; PERM_ROWS];
        let mut is_chain_dst = vec![Fp::ZERO; PERM_ROWS];
        let mut pop_in: [Vec<Fp>; 8] = core::array::from_fn(|_| vec![Fp::ZERO; PERM_ROWS]);
        let mut pad_in: [Vec<Fp>; 8] = core::array::from_fn(|_| vec![Fp::ZERO; PERM_ROWS]);
        let mut h: [Vec<Fp>; 4] = core::array::from_fn(|_| vec![Fp::ZERO; PERM_ROWS]);

        let mut blk0 = 0usize;
        for sp in spans {
            if sp.len == 0 || sp.start.checked_add(sp.len)? > byte_rows {
                return None;
            }
            let n_limbs = num_limbs(sp.len);
            let n_blocks = num_blocks(sp.len);
            if blk0.checked_add(n_blocks)? > PERM_ROWS {
                return None;
            }
            for j in 0..n_limbs {
                let r_start = sp.start + SEG_CHUNK_WIDTH * j;
                let r_end = (sp.start + SEG_CHUNK_WIDTH * (j + 1)).min(sp.start + sp.len) - 1;
                is_cstart[r_start] = Fp::ONE;
                is_cend[r_end] = Fp::ONE;
                seg_blk[r_end] = Fp::new((blk0 + j / 8) as u64);
                seg_lane[r_end] = Fp::new((j % 8) as u64);
            }
            for b in 0..n_blocks {
                let row = blk0 + b;
                for lane in 0..8 {
                    if 8 * b + lane < n_limbs {
                        pop_in[lane][row] = Fp::ONE;
                    } else {
                        pad_in[lane][row] = Fp::ONE;
                    }
                }
                if b + 1 < n_blocks {
                    is_chain_src[row] = Fp::ONE;
                }
                if b >= 1 {
                    is_chain_dst[row] = Fp::ONE;
                }
            }
            let last = blk0 + n_blocks - 1;
            is_last_blk[last] = Fp::ONE;
            for k in 0..4 {
                h[k][last] = sp.commitment[k];
            }
            blk0 += n_blocks;
        }

        Some(Self {
            is_cstart,
            is_cend,
            seg_blk,
            seg_lane,
            is_last_blk,
            is_chain_src,
            is_chain_dst,
            pop_in,
            pad_in,
            h,
            total_blocks: blk0,
        })
    }

    pub fn write_to(
        &self,
        byte_table: &str,
        mut set: impl FnMut(&str, &str, Vec<Fp>) -> Result<(), WitnessError>,
    ) -> Result<(), WitnessError> {
        set(byte_table, "is_cstart", self.is_cstart.clone())?;
        set(byte_table, "is_cend", self.is_cend.clone())?;
        set(byte_table, "seg_blk", self.seg_blk.clone())?;
        set(byte_table, "seg_lane", self.seg_lane.clone())?;
        set("perm", "is_last_blk", self.is_last_blk.clone())?;
        set("perm", "is_chain_src", self.is_chain_src.clone())?;
        set("perm", "is_chain_dst", self.is_chain_dst.clone())?;
        for lane in 0..8 {
            set("perm", &indexed("pop_in", lane), self.pop_in[lane].clone())?;
            set("perm", &indexed("pad_in", lane), self.pad_in[lane].clone())?;
        }
        for k in 0..4 {
            set("perm", &h_name(k), self.h[k].clone())?;
        }
        Ok(())
    }

    pub fn write_public(&self, byte_table: &str, pi: &mut PublicInputs) -> Result<(), WitnessError> {
        self.write_to(byte_table, |t, c, v| pi.set(t, c, v))
    }
}

/// Committed commitment columns shared by Hop 1 (`tok` + `acc_bnd` + `perm`) and Hop 3 (`sec` + `acc_bnd` + `perm`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitWitnessCols {
    pub acc_in: Vec<Fp>,
    pub acc_out: Vec<Fp>,
    pub acc_bnd: [Fp; 2],
    pub perm_in: Vec<[Fp; 12]>,
}

impl CommitWitnessCols {
    /// Build honest accumulator and `Poseidon2` permutation witness columns for `spans` (with raw
    /// bytes at `bytes[sp.start..sp.start+sp.len]` and blinding salts `salts[i]`).
    pub fn build(
        byte_rows: usize,
        bytes: &[u64],
        live: &[u64],
        spans: &[CommitSpan],
        salts: &[WordSalt],
    ) -> Option<(CommitPublicCols, Self)> {
        if spans.len() != salts.len() || bytes.len() != byte_rows || live.len() != byte_rows {
            return None;
        }
        let pub_cols = CommitPublicCols::build(byte_rows, spans)?;
        let mut acc_in = vec![Fp::ZERO; byte_rows];
        let mut acc_out = vec![Fp::ZERO; byte_rows];
        let base = Fp::new(SEG_BASE);
        let mut prev = Fp::ZERO;
        for r in 0..byte_rows {
            acc_in[r] = prev;
            if live[r] == 1 {
                let start_flag = pub_cols.is_cstart[r];
                acc_out[r] = (Fp::ONE - start_flag) * base * acc_in[r] + Fp::new(bytes[r]) + Fp::ONE;
            } else {
                acc_out[r] = Fp::ZERO;
            }
            prev = acc_out[r];
        }
        let acc_bnd = [acc_in[0], acc_out[byte_rows - 1]];

        let mut perm_in = vec![[Fp::ZERO; 12]; PERM_ROWS];
        let mut blk0 = 0usize;
        for (sp, salt) in spans.iter().zip(salts) {
            let n_limbs = num_limbs(sp.len);
            let n_blocks = num_blocks(sp.len);
            let mut chain = *salt;
            for b in 0..n_blocks {
                let row = blk0 + b;
                let mut input = [Fp::ZERO; 12];
                for lane in 0..8 {
                    let j = 8 * b + lane;
                    if j < n_limbs {
                        let r_end = (sp.start + SEG_CHUNK_WIDTH * (j + 1)).min(sp.start + sp.len) - 1;
                        input[lane] = acc_out[r_end];
                    }
                }
                input[8..12].copy_from_slice(&chain);
                perm_in[row] = input;
                chain = poseidon2_compress(input);
            }
            blk0 += n_blocks;
        }

        Some((pub_cols, Self { acc_in, acc_out, acc_bnd, perm_in }))
    }

    pub fn write_witness(&self, byte_table: &str, w: &mut Witness) -> Result<(), WitnessError> {
        w.set(byte_table, "acc_in", self.acc_in.clone())?;
        w.set(byte_table, "acc_out", self.acc_out.clone())?;
        w.set("acc_bnd", "acc", self.acc_bnd.to_vec())?;
        for i in 0..12 {
            w.set("perm", &indexed("in", i), self.perm_in.iter().map(|r| r[i]).collect())?;
        }
        let names = sbox_columns();
        let mut sboxes: Vec<Vec<Fp>> = (0..POSEIDON2_SBOXES).map(|_| Vec::with_capacity(PERM_ROWS)).collect();
        let mut trace = Vec::with_capacity(POSEIDON2_SBOXES);
        for input in &self.perm_in {
            let mut s = [Fp::ZERO; 16];
            s[..12].copy_from_slice(input);
            trace.clear();
            poseidon2_permute_traced(&mut s, &mut trace);
            for (col, &v) in sboxes.iter_mut().zip(&trace) {
                col.push(v);
            }
        }
        for (name, col) in names.iter().zip(sboxes) {
            w.set("perm", name, col)?;
        }
        Ok(())
    }
}

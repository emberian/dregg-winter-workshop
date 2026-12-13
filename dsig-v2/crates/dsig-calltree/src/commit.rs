//! Hiding RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, domain `0x2A`) segment commitments
//! (`zkSegmentCommit` in `Dsig.CallTree.CallTree`) and circuit column builders for `tok`, `kblk`,
//! and `kf`.
//!
//! Every private segment (credentials and redacted JSON spans) is committed with a 32-byte
//! (`256`-bit) blinding salt as `TurboSHAKE256(salt || bytes, 0x2A)[0..32]`. Hop 1
//! (`calltree_json`) enforces this commitment 100% in-circuit for every redacted span via the
//! z-sliced `kblk` (`512` rows) and `kf` (`4096` rows) tables (`zkSegmentBinding_sound`), with
//! `keccakCalls = []` so hiding-mode verification requires zero coprocessor obligations.
//! Credential commitments are signed and never opened.

use dsig_field::Fp;
use dsig_field::keccak::{PI_SRC, RC12, RHO, turboshake256};
use dsig_piop::{PublicInputs, Witness, WitnessError};

use crate::CALLTREE_DOMAIN;

/// Blinding salt byte length (`zkSegSaltBytes` = 32 bytes / 256 bits).
pub const SEG_SALT_BYTES: usize = 32;
/// Commitment digest byte length (`zkSegCommitBytes` = 32 bytes / 256 bits).
pub const SEG_COMMIT_BYTES: usize = 32;
/// `TurboSHAKE256` sponge rate in bytes (`zkSegRate` = 136 bytes = 17 `u64` lanes).
pub const SEG_RATE: usize = 136;
/// Maximum `Keccak-p[1600, 12]` permutations across all redacted spans in Hop 1 (`zkSegMaxPerms`).
pub const SEG_MAX_PERMS: usize = 5;
/// Log row count of `kblk` (`zkKblkLogRows`).
pub const KBLK_LOG_ROWS: usize = 9;
/// Row count of `kblk` (`512` rows; first `320` are live).
pub const KBLK_ROWS: usize = 1 << KBLK_LOG_ROWS;
/// Log row count of `kf` (`zkKfLogRows`).
pub const KF_LOG_ROWS: usize = 12;
/// Row count of `kf` (`4096` rows; first `3840` are live).
pub const KF_ROWS: usize = 1 << KF_LOG_ROWS;

/// 32-byte (`256`-bit) hiding `TurboSHAKE256` commitment to a private segment.
pub type WordCommitment = [u8; SEG_COMMIT_BYTES];
/// 32-byte (`256`-bit) blinding salt sampled per private segment.
pub type WordSalt = [u8; SEG_SALT_BYTES];

/// Public layout of one committed private segment span inside a byte table (`tok`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommitSpan {
    pub start: usize,
    pub len: usize,
    pub commitment: WordCommitment,
}

/// Number of `136`-byte `TurboSHAKE256` blocks for `salt (32 B) || bytes (len B)` (`zkSegNumBlocks`).
pub fn num_blocks(len: usize) -> usize {
    (SEG_SALT_BYTES + len) / SEG_RATE + 1
}

/// Hiding + binding 256-bit `TurboSHAKE256` commitment `TurboSHAKE256(salt || bytes, 0x2A)[0..32]`
/// (`zkSegmentCommit`).
pub fn segment_commit(bytes: &[u8], salt: &WordSalt) -> WordCommitment {
    let mut input = Vec::with_capacity(SEG_SALT_BYTES + bytes.len());
    input.extend_from_slice(salt);
    input.extend_from_slice(bytes);
    let mut out = [0u8; SEG_COMMIT_BYTES];
    turboshake256(&input, CALLTREE_DOMAIN, &mut out);
    out
}

fn indexed(prefix: &str, i: usize) -> String {
    format!("{prefix}_{i}")
}

fn plain(prefix: &str, i: usize) -> String {
    format!("{prefix}{i}")
}

/// Public commitment-layout columns of Hop 1 (`tok` + `kblk`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitPublicCols {
    pub seg_z0: Vec<Fp>,
    pub seg_lane: Vec<Fp>,
    pub is_first_blk: Vec<Fp>,
    pub is_chain_src: Vec<Fp>,
    pub is_chain_dst: Vec<Fp>,
    pub is_last_blk: Vec<Fp>,
    pub pop: [Vec<Fp>; 17],
    pub pad: [Vec<Fp>; 17],
    pub padv: [Vec<Fp>; 17],
    pub h: [Vec<Fp>; 4],
    pub total_blocks: usize,
}

impl CommitPublicCols {
    /// Build public layout columns for `spans` inside a byte table of `byte_rows` rows.
    /// Returns `None` if any span is empty, out of bounds, or exceeds `SEG_MAX_PERMS` blocks.
    pub fn build(byte_rows: usize, spans: &[CommitSpan]) -> Option<Self> {
        let mut seg_z0 = vec![Fp::ZERO; byte_rows];
        let mut seg_lane = vec![Fp::ZERO; byte_rows];
        let mut is_first_blk = vec![Fp::ZERO; KBLK_ROWS];
        let mut is_chain_src = vec![Fp::ZERO; KBLK_ROWS];
        let mut is_chain_dst = vec![Fp::ZERO; KBLK_ROWS];
        let mut is_last_blk = vec![Fp::ZERO; KBLK_ROWS];
        let mut pop: [Vec<Fp>; 17] = core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]);
        let mut pad: [Vec<Fp>; 17] = core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]);
        let mut padv: [Vec<Fp>; 17] = core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]);
        let mut h: [Vec<Fp>; 4] = core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]);

        let mut blk0 = 0usize;
        for sp in spans {
            if sp.len == 0 || sp.start.checked_add(sp.len)? > byte_rows {
                return None;
            }
            let n_blocks = num_blocks(sp.len);
            if blk0.checked_add(n_blocks)? > SEG_MAX_PERMS {
                return None;
            }
            let total_len = SEG_SALT_BYTES + sp.len;
            for o in 0..sp.len {
                let g_pos = SEG_SALT_BYTES + o;
                let b = g_pos / SEG_RATE;
                let pos = g_pos % SEG_RATE;
                let lane = pos / 8;
                let boff = pos % 8;
                seg_z0[sp.start + o] = Fp::new((64 * (blk0 + b) + 8 * boff) as u64);
                seg_lane[sp.start + o] = Fp::new(lane as u64);
            }
            for b in 0..n_blocks {
                for z in 0..64 {
                    let row = 64 * (blk0 + b) + z;
                    if b == 0 {
                        is_first_blk[row] = Fp::ONE;
                    }
                    if b + 1 < n_blocks {
                        is_chain_src[row] = Fp::ONE;
                    }
                    if b >= 1 {
                        is_chain_dst[row] = Fp::ONE;
                    }
                    if b + 1 == n_blocks {
                        is_last_blk[row] = Fp::ONE;
                        for k in 0..4 {
                            let bit = (sp.commitment[8 * k + z / 8] >> (z % 8)) & 1;
                            h[k][row] = Fp::new(u64::from(bit));
                        }
                    }
                    for l in 0..17 {
                        let pos = 8 * l + z / 8;
                        let g_pos = SEG_RATE * b + pos;
                        if g_pos >= SEG_SALT_BYTES && g_pos < total_len {
                            pop[l][row] = Fp::ONE;
                        } else if g_pos >= total_len {
                            pad[l][row] = Fp::ONE;
                            let pad_byte = (if g_pos == total_len { CALLTREE_DOMAIN } else { 0 })
                                ^ (if pos == 135 { 0x80 } else { 0 });
                            padv[l][row] = Fp::new(u64::from((pad_byte >> (z % 8)) & 1));
                        }
                    }
                }
            }
            blk0 += n_blocks;
        }

        Some(Self {
            seg_z0,
            seg_lane,
            is_first_blk,
            is_chain_src,
            is_chain_dst,
            is_last_blk,
            pop,
            pad,
            padv,
            h,
            total_blocks: blk0,
        })
    }

    pub fn write_to(
        &self,
        byte_table: &str,
        mut set: impl FnMut(&str, &str, Vec<Fp>) -> Result<(), WitnessError>,
    ) -> Result<(), WitnessError> {
        set(byte_table, "seg_z0", self.seg_z0.clone())?;
        set(byte_table, "seg_lane", self.seg_lane.clone())?;
        set("kblk", "is_first_blk", self.is_first_blk.clone())?;
        set("kblk", "is_chain_src", self.is_chain_src.clone())?;
        set("kblk", "is_chain_dst", self.is_chain_dst.clone())?;
        set("kblk", "is_last_blk", self.is_last_blk.clone())?;
        for l in 0..17 {
            set("kblk", &indexed("pop", l), self.pop[l].clone())?;
            set("kblk", &indexed("pad", l), self.pad[l].clone())?;
            set("kblk", &indexed("padv", l), self.padv[l].clone())?;
        }
        for k in 0..4 {
            set("kblk", &plain("h", k), self.h[k].clone())?;
        }
        Ok(())
    }

    pub fn write_public(&self, byte_table: &str, pi: &mut PublicInputs) -> Result<(), WitnessError> {
        self.write_to(byte_table, |t, c, v| pi.set(t, c, v))
    }
}

/// Committed commitment columns of Hop 1 (`tok` bits + `kblk` + `kf`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitWitnessCols {
    pub tok_bits: [Vec<Fp>; 8],
    pub kblk_prev: [Vec<Fp>; 25],
    pub kblk_msg: [Vec<Fp>; 17],
    pub kblk_in: [Vec<Fp>; 17],
    pub kblk_out: [Vec<Fp>; 25],
    pub kf_a: [Vec<Fp>; 25],
    pub kf_c: [Vec<Fp>; 5],
    pub kf_q: [Vec<Fp>; 5],
    pub kf_r: [Vec<Fp>; 5],
    pub kf_cp: [Vec<Fp>; 5],
    pub kf_d: [Vec<Fp>; 5],
    pub kf_t: [Vec<Fp>; 25],
    pub kf_b: [Vec<Fp>; 25],
    pub kf_o: [Vec<Fp>; 25],
}

impl CommitWitnessCols {
    fn fill_perm(&mut self, p: usize, prev_st: [u64; 25], msg_lanes: [u64; 17]) -> [u64; 25] {
        let mut st = prev_st;
        for l in 0..17 {
            st[l] ^= msg_lanes[l];
        }
        for z in 0..64 {
            let row = 64 * p + z;
            for l in 0..25 {
                self.kblk_prev[l][row] = Fp::new((prev_st[l] >> z) & 1);
            }
            for l in 0..17 {
                self.kblk_msg[l][row] = Fp::new((msg_lanes[l] >> z) & 1);
                self.kblk_in[l][row] = Fp::new((st[l] >> z) & 1);
            }
        }

        for (rnd, &rc) in RC12.iter().enumerate() {
            let mut c = [0u64; 5];
            for x in 0..5 {
                c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
            }
            let cp: [u64; 5] = core::array::from_fn(|x| c[x].rotate_left(1));
            let d: [u64; 5] = core::array::from_fn(|x| c[(x + 4) % 5] ^ cp[(x + 1) % 5]);
            let t: [u64; 25] = core::array::from_fn(|l| st[l] ^ d[l % 5]);
            let b: [u64; 25] = core::array::from_fn(|i| {
                let s = PI_SRC[i];
                t[s].rotate_left(RHO[s])
            });
            let mut o = [0u64; 25];
            for i in 0..25 {
                let y = 5 * (i / 5);
                let i1 = (i + 1) % 5 + y;
                let i2 = (i + 2) % 5 + y;
                o[i] = b[i] ^ ((!b[i1]) & b[i2]);
            }
            o[0] ^= rc;

            for z in 0..64 {
                let row = 768 * p + 64 * rnd + z;
                for l in 0..25 {
                    self.kf_a[l][row] = Fp::new((st[l] >> z) & 1);
                    self.kf_t[l][row] = Fp::new((t[l] >> z) & 1);
                    self.kf_b[l][row] = Fp::new((b[l] >> z) & 1);
                    self.kf_o[l][row] = Fp::new((o[l] >> z) & 1);
                }
                for x in 0..5 {
                    let sum = ((st[x] >> z) & 1)
                        + ((st[x + 5] >> z) & 1)
                        + ((st[x + 10] >> z) & 1)
                        + ((st[x + 15] >> z) & 1)
                        + ((st[x + 20] >> z) & 1);
                    let half = sum >> 1;
                    let q = half.min(1);
                    let r = half - q;
                    self.kf_c[x][row] = Fp::new(sum & 1);
                    self.kf_q[x][row] = Fp::new(q);
                    self.kf_r[x][row] = Fp::new(r);
                    self.kf_cp[x][row] = Fp::new((cp[x] >> z) & 1);
                    self.kf_d[x][row] = Fp::new((d[x] >> z) & 1);
                }
            }
            st = o;
        }

        for z in 0..64 {
            let row = 64 * p + z;
            for l in 0..25 {
                self.kblk_out[l][row] = Fp::new((st[l] >> z) & 1);
            }
        }
        st
    }

    /// Build honest bit-decomposition, `kblk`, and z-sliced `kf` (`Keccak-p[1600, 12]`) witness
    /// columns for `spans` (with raw bytes at `bytes[sp.start..sp.start+sp.len]` and salts `salts[i]`).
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
        let mut tok_bits: [Vec<Fp>; 8] = core::array::from_fn(|_| vec![Fp::ZERO; byte_rows]);
        for r in 0..byte_rows {
            let b = bytes[r];
            for k in 0..8 {
                tok_bits[k][r] = Fp::new((b >> k) & 1);
            }
        }

        let mut wit = Self {
            tok_bits,
            kblk_prev: core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]),
            kblk_msg: core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]),
            kblk_in: core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]),
            kblk_out: core::array::from_fn(|_| vec![Fp::ZERO; KBLK_ROWS]),
            kf_a: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_c: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_q: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_r: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_cp: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_d: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_t: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_b: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
            kf_o: core::array::from_fn(|_| vec![Fp::ZERO; KF_ROWS]),
        };

        let mut blk0 = 0usize;
        for (sp, salt) in spans.iter().zip(salts) {
            let n_blocks = num_blocks(sp.len);
            let total_len = SEG_SALT_BYTES + sp.len;
            let mut prev_st = [0u64; 25];
            for b in 0..n_blocks {
                let mut block = [0u8; SEG_RATE];
                for pos in 0..SEG_RATE {
                    let g_pos = SEG_RATE * b + pos;
                    block[pos] = if g_pos < SEG_SALT_BYTES {
                        salt[g_pos]
                    } else if g_pos < total_len {
                        bytes[sp.start + (g_pos - SEG_SALT_BYTES)] as u8
                    } else {
                        (if g_pos == total_len { CALLTREE_DOMAIN } else { 0 })
                            ^ (if pos == 135 { 0x80 } else { 0 })
                    };
                }
                let msg_lanes: [u64; 17] = core::array::from_fn(|l| {
                    u64::from_le_bytes(block[8 * l..8 * (l + 1)].try_into().expect("8 bytes"))
                });
                prev_st = wit.fill_perm(blk0 + b, prev_st, msg_lanes);
            }
            blk0 += n_blocks;
        }
        // Populate unused live permutation slots with `Keccak-p[1600, 12](0)`.
        for p in blk0..SEG_MAX_PERMS {
            wit.fill_perm(p, [0u64; 25], [0u64; 17]);
        }

        Some((pub_cols, wit))
    }

    pub fn write_witness(&self, byte_table: &str, w: &mut Witness) -> Result<(), WitnessError> {
        for k in 0..8 {
            w.set(byte_table, &plain("b", k), self.tok_bits[k].clone())?;
        }
        for l in 0..25 {
            w.set("kblk", &indexed("prev", l), self.kblk_prev[l].clone())?;
            w.set("kblk", &indexed("out", l), self.kblk_out[l].clone())?;
            w.set("kf", &plain("a", l), self.kf_a[l].clone())?;
            w.set("kf", &plain("t", l), self.kf_t[l].clone())?;
            w.set("kf", &plain("b", l), self.kf_b[l].clone())?;
            w.set("kf", &plain("o", l), self.kf_o[l].clone())?;
        }
        for l in 0..17 {
            w.set("kblk", &indexed("msg", l), self.kblk_msg[l].clone())?;
            w.set("kblk", &indexed("in", l), self.kblk_in[l].clone())?;
        }
        for x in 0..5 {
            w.set("kf", &plain("c", x), self.kf_c[x].clone())?;
            w.set("kf", &plain("q", x), self.kf_q[x].clone())?;
            w.set("kf", &plain("r", x), self.kf_r[x].clone())?;
            w.set("kf", &plain("cp", x), self.kf_cp[x].clone())?;
            w.set("kf", &plain("d", x), self.kf_d[x].clone())?;
        }
        Ok(())
    }
}

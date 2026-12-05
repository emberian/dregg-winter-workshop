//! HVZK proof of an AES-128-GCM tag: the prover knows a key `K` with
//! `GHASH_H(X) ^ E_K(J0) = tag`, where `H = E_K(0^128)`, `J0 = iv || 0^31 || 1` and `X` is the
//! GHASH input of public `(aad, ct)`. The statement is `(iv, aad, ct, tag)`; the key stays private.
//!
//! The system proved is `Dsig.Emit.Aes128Gcm.aes128GcmDescriptor m`, loaded under its pin
//! ([`crate::pinned`]), one pinned shape per number `m` of 16-byte GHASH blocks. Three tables:
//!
//! * `aes` (16 rows): row `r <= 10` is round `r` of the key schedule and of the two encryptions
//!   `E_K(0^128)` (`h`) and `E_K(J0)` (`j`); row 11 holds `GHASH_H(X)` and `E_K(J0)` next to the
//!   public tag.
//! * `sbox` (256 rows): the S-box, with one multiplicity column per place that reads it.
//! * `gh` (`>= 128 m` rows): row `128 i + j` is step `j` of SP 800-38D Algorithm 1 for block `i`.
//!
//! [`Aes128GcmPtCircuit`] proves `Dsig.Emit.Aes128Gcm.aes128GcmPtDescriptor m n`, which contains
//! the three tables above unchanged and adds GCTR over `n` ciphertext blocks with a committed
//! plaintext and selective disclosure:
//!
//! * `rk` (16 rows): row `r <= 10` holds round key `r`, read from `aes`.
//! * `csb` (256 rows): a second S-box, the target of the S-box lookups of `ctr`.
//! * `ctr` (`>= 16 n` rows): rows `16 c ..= 16 c + 10` encrypt counter block `iv || [c + 2]_32`;
//!   row `16 c + 10` holds the plaintext bits `pt` next to the public ciphertext bytes `cx`, their
//!   presence mask `cm`, the disclosure mask `dm` and the disclosed bytes `dp`.
//!
//! Its statement is `(iv, aad, ct, tag, disclosure)`; key and plaintext stay private.
//! `Dsig.Emit.Aes128Gcm.aes128GcmPtDescriptor_sound_key` concludes, for the key and plaintext read
//! from the witness (`keyOf`, `ptOf`), the tag, `ptOf = gctr key iv ct`, and that every disclosed
//! position is a position of `ct` whose plaintext byte is the disclosed one.
//!
//! This module only assigns columns by name; every relation between them is in the descriptor.

use std::sync::OnceLock;

use crate::aes128_gcm::{Aes128, gf256_mul, sbox_table};
use crate::pinned::Pinned;
use dsig_field::Fp;
use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

pub const PROTOCOL: &[u8] = b"dsig-realcrypto/aes128-gcm-tag";

pub const AES_TABLE: &str = "aes";
pub const SBOX_TABLE: &str = "sbox";
pub const GH_TABLE: &str = "gh";

/// Rows of `aes`.
pub const AES_ROWS: usize = 16;
/// Row of the last AES round, holding `E_K(0^128)` and `E_K(J0)` in `ho`, `jo`.
pub const LAST_ROUND: usize = 10;
/// Row of the tag check.
pub const TAG_ROW: usize = 11;
/// `gh` rows per GHASH block.
pub const GH_STEPS: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Aes128GcmError {
    /// No pinned descriptor has this many GHASH blocks.
    UnsupportedBlocks(usize),
    /// The message has a different GHASH block count than the circuit it was given to.
    BlockCount { circuit: usize, message: usize },
    Verify(ZkVerifyError),
    /// The ciphertext has more 16-byte blocks than the plaintext circuit encrypts.
    CiphertextBlocks { circuit: usize, message: usize },
    /// The disclosure is longer than the ciphertext (the descriptor's `c_dx` gates refuse a
    /// disclosed byte past its end; the statement API refuses the longer disclosure up front).
    DisclosureLength { disclosure: usize, ciphertext: usize },
}

/// SP 800-38D §7.1 step 5: `A || 0* || C || 0* || [len A]_64 || [len C]_64`.
pub fn ghash_input(aad: &[u8], ct: &[u8]) -> Vec<u8> {
    let mut x = Vec::with_capacity(aad.len() + ct.len() + 48);
    for part in [aad, ct] {
        x.extend_from_slice(part);
        x.resize(x.len().next_multiple_of(16), 0);
    }
    x.extend_from_slice(&(8 * aad.len() as u64).to_be_bytes());
    x.extend_from_slice(&(8 * ct.len() as u64).to_be_bytes());
    x
}

/// The number `m` of GHASH blocks of `(aad, ct)`.
pub fn ghash_blocks(aad: &[u8], ct: &[u8]) -> usize {
    aad.len().div_ceil(16) + ct.len().div_ceil(16) + 1
}

/// One encryption's columns in one row of `aes`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BlockRow {
    /// `s`: the state entering the round, one field element per byte.
    pub s: [Fp; 16],
    /// `t`: the S-box outputs (row 11: `GHASH_H(X)` for `h`, `E_K(J0)` for `j`).
    pub t: [u8; 16],
    /// `d`: `a_0 ^ a_1` per MixColumns output byte.
    pub d: [u8; 16],
    /// `o`: the state leaving the round.
    pub o: [u8; 16],
}

/// The committed contents of one row of `aes`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AesRow {
    pub k: [u8; 16],
    pub kp: [u8; 16],
    pub g: [u8; 4],
    pub h: BlockRow,
    pub j: BlockRow,
    pub mch: Fp,
    pub mfe: Fp,
    pub mhk: Fp,
}

/// The committed contents of one row of `sbox`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SboxRow {
    pub mk: [Fp; 4],
    pub mh: [Fp; 16],
    pub mj: [Fp; 16],
}

/// The committed contents of one row of `gh`. Blocks are big-endian `u128`, so GCM bit `k` is
/// bit `127 - k` of the integer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GhRow {
    pub zp: u128,
    pub v: u128,
    pub w: u128,
    /// The bytes of `Z_(j+1)`.
    pub z: [Fp; 16],
    /// The bytes of `V_(j+1)`.
    pub vn: [Fp; 16],
    pub mch: Fp,
    pub mnb: Fp,
    pub mfs: Fp,
}

/// A full assignment of the three tables plus the public values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Aes128GcmTrace {
    pub aes: Vec<AesRow>,
    pub sbox: Vec<SboxRow>,
    pub gh: Vec<GhRow>,
    pub iv: [u8; 12],
    /// The GHASH input, `16 m` bytes.
    pub x: Vec<u8>,
    pub tag: [u8; 16],
}

/// Which of the three users of the S-box an evaluation belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SboxUser {
    KeySchedule,
    H,
    J,
}

/// One S-box evaluation of the trace: `round` in `1..=10`, `byte` in `0..4` for the key schedule
/// and `0..16` for the encryptions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SboxSite {
    pub user: SboxUser,
    pub round: usize,
    pub byte: usize,
}

/// A pinned descriptor and its shape.
pub struct Aes128GcmCircuit {
    desc: PiopDescriptor,
    blocks: usize,
    gh_rows: usize,
}

const AES_BIT_FAMILIES: [&str; 8] = ["k", "kp", "ho", "ht", "hd", "jo", "jt", "jd"];
const GH_BIT_FAMILIES: [&str; 3] = ["zp", "v", "w"];

/// Position read by ShiftRows for byte `i`.
fn sr_idx(i: usize) -> usize {
    (i + 4 * (i % 4)) % 16
}

/// The S-box output at the ShiftRows position `q` rows below byte `i` in its column.
fn col_byte(t: &[u8; 16], i: usize, q: usize) -> u8 {
    t[sr_idx(i / 4 * 4 + (i % 4 + q) % 4)]
}

/// The `d` column family of a row whose S-box outputs are `t`: `a_0 ^ a_1` per output byte.
pub fn d_of(t: &[u8; 16]) -> [u8; 16] {
    core::array::from_fn(|i| col_byte(t, i, 0) ^ col_byte(t, i, 1))
}

/// The state leaving an AES round whose S-box outputs are `t`, with `d = d_of(t)`, under round
/// key `k`: MixColumns for rounds `1..=9`, none for the last.
fn round_out(t: &[u8; 16], d: &[u8; 16], k: &[u8; 16], last: bool) -> [u8; 16] {
    core::array::from_fn(|i| {
        if last {
            col_byte(t, i, 0) ^ k[i]
        } else {
            gf256_mul(d[i], 2) ^ col_byte(t, i, 1) ^ col_byte(t, i, 2) ^ col_byte(t, i, 3) ^ k[i]
        }
    })
}

fn fp_bytes(b: &[u8; 16]) -> [Fp; 16] {
    b.map(|x| Fp::new(x as u64))
}

fn gf128_shift(v: u128) -> u128 {
    if v & 1 == 1 { (v >> 1) ^ (0xe1 << 120) } else { v >> 1 }
}

impl AesRow {
    fn bits(&self, family: &str) -> &[u8; 16] {
        match family {
            "k" => &self.k,
            "kp" => &self.kp,
            "ho" => &self.h.o,
            "ht" => &self.h.t,
            "hd" => &self.h.d,
            "jo" => &self.j.o,
            "jt" => &self.j.t,
            "jd" => &self.j.d,
            _ => unreachable!("bit family"),
        }
    }
}

impl GhRow {
    fn bits(&self, family: &str) -> u128 {
        match family {
            "zp" => self.zp,
            "v" => self.v,
            "w" => self.w,
            _ => unreachable!("bit family"),
        }
    }
}

impl Aes128GcmTrace {
    /// Reset every multiplicity column to the number of selected source rows whose tuple equals
    /// the row's target tuple, for the trace as it stands. Source tuples that equal no target
    /// row are counted nowhere.
    pub fn count_multiplicities(&mut self) {
        let blocks = self.x.len() / 16;
        let sbox = sbox_table();
        for row in &mut self.aes {
            (row.mch, row.mfe, row.mhk) = (Fp::ZERO, Fp::ZERO, Fp::ZERO);
        }
        for row in &mut self.gh {
            (row.mch, row.mnb, row.mfs) = (Fp::ZERO, Fp::ZERO, Fp::ZERO);
        }
        self.sbox.iter_mut().for_each(|row| *row = SboxRow::default());

        for r in 1..=LAST_ROUND {
            let (row, prev) = (self.aes[r], self.aes[r - 1]);
            for j in 0..4 {
                let x = row.kp[12 + (j + 1) % 4];
                if sbox[x as usize] == row.g[j] {
                    self.sbox[x as usize].mk[j] += Fp::ONE;
                }
            }
            for i in 0..16 {
                for (blk, to_h) in [(&row.h, true), (&row.j, false)] {
                    let x = blk.s[i].value();
                    if x < 256 && sbox[x as usize] == blk.t[i] {
                        let m = &mut self.sbox[x as usize];
                        *(if to_h { &mut m.mh[i] } else { &mut m.mj[i] }) += Fp::ONE;
                    }
                }
            }
            if row.kp == prev.k && row.h.s == fp_bytes(&prev.h.o) && row.j.s == fp_bytes(&prev.j.o) {
                self.aes[r - 1].mch += Fp::ONE;
            }
        }
        if self.aes[TAG_ROW].j.t == self.aes[LAST_ROUND].j.o {
            self.aes[LAST_ROUND].mfe += Fp::ONE;
        }
        let last = GH_STEPS * blocks - 1;
        if fp_bytes(&self.aes[TAG_ROW].h.t) == self.gh[last].z {
            self.gh[last].mfs += Fp::ONE;
        }

        let h = self.aes[LAST_ROUND].h.o;
        for r in 0..GH_STEPS * blocks {
            let row = self.gh[r];
            if r % GH_STEPS == 0 {
                if row.v.to_be_bytes() == h {
                    self.aes[LAST_ROUND].mhk += Fp::ONE;
                }
                if r > 0 && fp_bytes(&row.w.to_be_bytes()) == self.gh[r - 1].z {
                    self.gh[r - 1].mnb += Fp::ONE;
                }
            } else {
                let prev = self.gh[r - 1];
                if fp_bytes(&row.zp.to_be_bytes()) == prev.z
                    && fp_bytes(&row.v.to_be_bytes()) == prev.vn
                    && row.w == prev.w.rotate_left(1)
                {
                    self.gh[r - 1].mch += Fp::ONE;
                }
            }
        }
    }
}

/// The public columns of `aes` and `gh` for the statement `(iv, X, tag)`.
fn tag_public_columns(gh_rows: usize, iv: &[u8; 12], x: &[u8], tag: &[u8; 16]) -> Vec<(&'static str, String, Vec<Fp>)> {
    let at = |rows: usize, row: usize, v: u64| {
        let mut col = vec![Fp::ZERO; rows];
        col[row] = Fp::new(v);
        col
    };
    let mut cols = Vec::with_capacity(96 + 16 + 1);
    for n in 0..96 {
        cols.push((AES_TABLE, format!("iv{n}"), at(AES_ROWS, 0, ((iv[n / 8] >> (n % 8)) & 1) as u64)));
    }
    for (i, &b) in tag.iter().enumerate() {
        cols.push((AES_TABLE, format!("tag{i}"), at(AES_ROWS, TAG_ROW, b as u64)));
    }
    let mut xb = vec![Fp::ZERO; gh_rows];
    for (r, slot) in xb.iter_mut().enumerate().take(8 * x.len()) {
        *slot = Fp::new(((x[r / 8] >> (7 - r % 8)) & 1) as u64);
    }
    cols.push((GH_TABLE, "xb".to_string(), xb));
    cols
}

fn bit_fp(b: bool) -> Fp {
    Fp::new(b as u64)
}

/// Fill the committed columns of `aes`, `sbox` and `gh` from `tr`.
fn put_tag_columns(put: &mut dyn FnMut(&str, String, Vec<Fp>), tr: &Aes128GcmTrace) {
    for family in AES_BIT_FAMILIES {
        for n in 0..128 {
            put(AES_TABLE, format!("{family}{n}"), tr.aes.iter().map(|r| bit_fp((r.bits(family)[n / 8] >> (n % 8)) & 1 == 1)).collect());
        }
    }
    for n in 0..32 {
        put(AES_TABLE, format!("g{n}"), tr.aes.iter().map(|r| bit_fp((r.g[n / 8] >> (n % 8)) & 1 == 1)).collect());
    }
    for i in 0..16 {
        put(AES_TABLE, format!("hs{i}"), tr.aes.iter().map(|r| r.h.s[i]).collect());
        put(AES_TABLE, format!("js{i}"), tr.aes.iter().map(|r| r.j.s[i]).collect());
    }
    put(AES_TABLE, "mch".into(), tr.aes.iter().map(|r| r.mch).collect());
    put(AES_TABLE, "mfe".into(), tr.aes.iter().map(|r| r.mfe).collect());
    put(AES_TABLE, "mhk".into(), tr.aes.iter().map(|r| r.mhk).collect());

    for j in 0..4 {
        put(SBOX_TABLE, format!("mk{j}"), tr.sbox.iter().map(|r| r.mk[j]).collect());
    }
    for i in 0..16 {
        put(SBOX_TABLE, format!("mh{i}"), tr.sbox.iter().map(|r| r.mh[i]).collect());
        put(SBOX_TABLE, format!("mj{i}"), tr.sbox.iter().map(|r| r.mj[i]).collect());
    }

    for family in GH_BIT_FAMILIES {
        for k in 0..128 {
            put(GH_TABLE, format!("{family}{k}"), tr.gh.iter().map(|r| bit_fp((r.bits(family) >> (127 - k)) & 1 == 1)).collect());
        }
    }
    for b in 0..16 {
        put(GH_TABLE, format!("z{b}"), tr.gh.iter().map(|r| r.z[b]).collect());
        put(GH_TABLE, format!("vn{b}"), tr.gh.iter().map(|r| r.vn[b]).collect());
    }
    put(GH_TABLE, "mch".into(), tr.gh.iter().map(|r| r.mch).collect());
    put(GH_TABLE, "mnb".into(), tr.gh.iter().map(|r| r.mnb).collect());
    put(GH_TABLE, "mfs".into(), tr.gh.iter().map(|r| r.mfs).collect());
}

impl Aes128GcmCircuit {
    /// The circuit for GHASH inputs of `blocks` blocks.
    pub fn for_blocks(blocks: usize) -> Result<&'static Self, Aes128GcmError> {
        static M2: OnceLock<Aes128GcmCircuit> = OnceLock::new();
        static M4: OnceLock<Aes128GcmCircuit> = OnceLock::new();
        static M7: OnceLock<Aes128GcmCircuit> = OnceLock::new();
        let (cell, pinned) = match blocks {
            2 => (&M2, Pinned::Aes128GcmM2),
            4 => (&M4, Pinned::Aes128GcmM4),
            7 => (&M7, Pinned::Aes128GcmM7),
            _ => return Err(Aes128GcmError::UnsupportedBlocks(blocks)),
        };
        Ok(cell.get_or_init(|| Self::load(pinned, blocks)))
    }

    /// The circuit for the GHASH block count of `(aad, ct)`.
    pub fn for_message(aad: &[u8], ct: &[u8]) -> Result<&'static Self, Aes128GcmError> {
        Self::for_blocks(ghash_blocks(aad, ct))
    }

    fn load(pinned: Pinned, blocks: usize) -> Self {
        let desc = pinned.load();
        let rows = |name: &str| desc.table(name).unwrap_or_else(|| panic!("table {name}")).1.rows();
        let gh_rows = rows(GH_TABLE);
        assert_eq!((rows(AES_TABLE), rows(SBOX_TABLE)), (AES_ROWS, 256), "aes and sbox table sizes");
        assert!(GH_STEPS * blocks <= gh_rows && gh_rows < 2 * GH_STEPS * blocks, "gh holds exactly {blocks} blocks");
        let (_, aes) = desc.table(AES_TABLE).expect("aes table");
        let (_, gh) = desc.table(GH_TABLE).expect("gh table");
        let aes_bits = AES_BIT_FAMILIES.iter().all(|w| (0..128).all(|n| aes.column(&format!("{w}{n}")).is_some()));
        let gh_bits = GH_BIT_FAMILIES.iter().all(|w| (0..128).all(|n| gh.column(&format!("{w}{n}")).is_some()));
        assert!(aes_bits && gh_bits && gh.column("xb").is_some(), "descriptor matches the AES-128-GCM layout");
        Self { desc, blocks, gh_rows }
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    /// The number `m` of GHASH blocks.
    pub fn blocks(&self) -> usize {
        self.blocks
    }

    /// Rows of `gh` (a power of two, at least `128 m`).
    pub fn gh_rows(&self) -> usize {
        self.gh_rows
    }

    /// `(table, rows)` for every table.
    pub fn table_rows(&self) -> Vec<(&str, usize)> {
        self.desc.tables().iter().map(|t| (t.name(), t.rows())).collect()
    }

    fn check_blocks(&self, x: &[u8]) -> Result<(), Aes128GcmError> {
        if x.len() == 16 * self.blocks {
            Ok(())
        } else {
            Err(Aes128GcmError::BlockCount { circuit: self.blocks, message: x.len() / 16 })
        }
    }

    /// The honest assignment for `key` and the statement `(iv, aad, ct)`; the tag it proves is
    /// the trace's `tag`.
    pub fn trace(&self, key: &[u8; 16], iv: &[u8; 12], aad: &[u8], ct: &[u8]) -> Result<Aes128GcmTrace, Aes128GcmError> {
        let x = ghash_input(aad, ct);
        self.check_blocks(&x)?;
        let sbox = sbox_table();
        Ok(self.trace_with(Aes128::new(key).round_keys(), iv, &x, &|_, b| sbox[b as usize]))
    }

    /// The assignment that follows the layout for arbitrary round keys and an arbitrary byte
    /// substitution `sub`, with everything downstream of them computed from them. It is the
    /// honest assignment exactly when `round_keys` is a key schedule and `sub` is the S-box.
    ///
    /// Panics unless `x` is `16 m` bytes.
    pub fn trace_with(&self, round_keys: &[[u8; 16]; 11], iv: &[u8; 12], x: &[u8], sub: &dyn Fn(SboxSite, u8) -> u8) -> Aes128GcmTrace {
        assert_eq!(x.len(), 16 * self.blocks, "GHASH input of {} blocks", self.blocks);
        let mut aes = vec![AesRow::default(); AES_ROWS];
        for (r, row) in aes.iter_mut().enumerate().take(LAST_ROUND + 1) {
            row.k = round_keys[r];
            if r >= 1 {
                row.kp = round_keys[r - 1];
                row.g = core::array::from_fn(|j| sub(SboxSite { user: SboxUser::KeySchedule, round: r, byte: j }, row.kp[12 + (j + 1) % 4]));
            }
        }
        let mut j0 = [0u8; 16];
        j0[..12].copy_from_slice(iv);
        j0[15] = 1;
        for (user, input) in [(SboxUser::H, [0u8; 16]), (SboxUser::J, j0)] {
            let mut state: [u8; 16] = core::array::from_fn(|i| input[i] ^ round_keys[0][i]);
            for (r, row) in aes.iter_mut().enumerate().take(LAST_ROUND + 1) {
                let k = row.k;
                let blk = if user == SboxUser::H { &mut row.h } else { &mut row.j };
                if r >= 1 {
                    blk.s = fp_bytes(&state);
                    blk.t = core::array::from_fn(|i| sub(SboxSite { user, round: r, byte: i }, state[i]));
                    blk.d = d_of(&blk.t);
                    state = round_out(&blk.t, &blk.d, &k, r == LAST_ROUND);
                }
                blk.o = state;
            }
        }

        let h = u128::from_be_bytes(aes[LAST_ROUND].h.o);
        let mut gh = vec![GhRow::default(); self.gh_rows];
        let mut y = 0u128;
        for (i, block) in x.chunks_exact(16).enumerate() {
            let xi = u128::from_be_bytes(block.try_into().expect("16 bytes"));
            let (mut z, mut v, mut w) = (0u128, h, y);
            for j in 0..GH_STEPS {
                let bit = ((w >> 127) ^ (xi >> (127 - j))) & 1;
                let z_next = if bit == 1 { z ^ v } else { z };
                let v_next = gf128_shift(v);
                gh[GH_STEPS * i + j] =
                    GhRow { zp: z, v, w, z: fp_bytes(&z_next.to_be_bytes()), vn: fp_bytes(&v_next.to_be_bytes()), ..GhRow::default() };
                (z, v, w) = (z_next, v_next, w.rotate_left(1));
            }
            y = z;
        }

        let fin_j = aes[LAST_ROUND].j.o;
        let fin = &mut aes[TAG_ROW];
        fin.h.t = y.to_be_bytes();
        fin.h.d = d_of(&fin.h.t);
        fin.j.t = fin_j;
        fin.j.d = d_of(&fin.j.t);
        let tag = core::array::from_fn(|i| fin.h.t[i] ^ fin.j.t[i]);

        let mut tr = Aes128GcmTrace { aes, sbox: vec![SboxRow::default(); 256], gh, iv: *iv, x: x.to_vec(), tag };
        tr.count_multiplicities();
        tr
    }

    /// The public columns of the statement `(iv, X, tag)`.
    fn public_columns(&self, iv: &[u8; 12], x: &[u8], tag: &[u8; 16]) -> Vec<(&'static str, String, Vec<Fp>)> {
        tag_public_columns(self.gh_rows, iv, x, tag)
    }

    /// Fill every committed and public column from `tr` (which need not be honest).
    pub fn witness(&self, tr: &Aes128GcmTrace) -> Witness<'_> {
        assert_eq!((tr.aes.len(), tr.sbox.len(), tr.gh.len()), (AES_ROWS, 256, self.gh_rows), "one entry per row");
        assert_eq!(tr.x.len(), 16 * self.blocks, "GHASH input of {} blocks", self.blocks);
        let mut wit = Witness::new(&self.desc);
        let mut put = |table: &str, name: String, v: Vec<Fp>| wit.set(table, &name, v).expect("column");
        put_tag_columns(&mut put, tr);
        for (table, name, v) in self.public_columns(&tr.iv, &tr.x, &tr.tag) {
            put(table, name, v);
        }
        wit
    }

    /// The statement `(iv, aad, ct, tag)` as the verifier's public columns.
    pub fn public_inputs(&self, iv: &[u8; 12], aad: &[u8], ct: &[u8], tag: &[u8; 16]) -> Result<PublicInputs<'_>, Aes128GcmError> {
        let x = ghash_input(aad, ct);
        self.check_blocks(&x)?;
        let mut p = PublicInputs::new(&self.desc);
        for (table, name, v) in self.public_columns(iv, &x, tag) {
            p.set(table, &name, v).expect("public column");
        }
        Ok(p)
    }

    /// Prove an arbitrary (possibly dishonest) assignment.
    pub fn prove_trace(&self, tr: &Aes128GcmTrace, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) = prove_zk(&self.witness(tr), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(&self, iv: &[u8; 12], aad: &[u8], ct: &[u8], tag: &[u8; 16], proof: &ZkPiopProof) -> Result<(), Aes128GcmError> {
        let public = self.public_inputs(iv, aad, ct, tag)?;
        verify_zk_closed(&public, proof, &mut Transcript::new(PROTOCOL)).map_err(Aes128GcmError::Verify)
    }
}

/// HVZK proof of knowledge of a key under which `(iv, aad, ct)` has the returned tag.
pub fn prove(key: &[u8; 16], iv: &[u8; 12], aad: &[u8], ct: &[u8], rng: &mut XofRng) -> Result<(ZkPiopProof, [u8; 16]), Aes128GcmError> {
    let c = Aes128GcmCircuit::for_message(aad, ct)?;
    let tr = c.trace(key, iv, aad, ct)?;
    Ok((c.prove_trace(&tr, rng), tr.tag))
}

/// Check a proof that the key the prover committed (round key 0, `keyOf` in
/// `Dsig.Emit.Aes128GcmSound`) gives `(iv, aad, ct)` the tag `tag`.
pub fn verify(iv: &[u8; 12], aad: &[u8], ct: &[u8], tag: &[u8; 16], proof: &ZkPiopProof) -> Result<(), Aes128GcmError> {
    Aes128GcmCircuit::for_message(aad, ct)?.verify(iv, aad, ct, tag, proof)
}

pub const PT_PROTOCOL: &[u8] = b"dsig-realcrypto/aes128-gcm-plaintext";

pub const RK_TABLE: &str = "rk";
pub const CSB_TABLE: &str = "csb";
pub const CTR_TABLE: &str = "ctr";

/// Rows of `rk`.
pub const RK_ROWS: usize = 16;
/// `ctr` rows per counter block.
pub const CTR_STEPS: usize = 16;

const CTR_BIT_FAMILIES: [&str; 5] = ["k", "et", "ed", "eo", "pt"];

/// The committed contents of one row of `rk`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RkRow {
    /// The round key of the row, one field element per byte.
    pub rk: [Fp; 16],
    pub mra: Fp,
    pub mr0: Fp,
    pub mrc: Fp,
}

/// The committed contents of one row of `ctr`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CtrRow {
    /// The round key of the row.
    pub k: [u8; 16],
    /// The state entering the round, one field element per byte.
    pub es: [Fp; 16],
    /// The S-box outputs.
    pub et: [u8; 16],
    /// `a_0 ^ a_1` per MixColumns output byte.
    pub ed: [u8; 16],
    /// The state leaving the row (row `16 c`: the counter block XOR round key 0).
    pub eo: [u8; 16],
    /// The plaintext block, read on row `16 c + 10`.
    pub pt: [u8; 16],
    pub mch: Fp,
}

impl CtrRow {
    fn bits(&self, family: &str) -> &[u8; 16] {
        match family {
            "k" => &self.k,
            "et" => &self.et,
            "ed" => &self.ed,
            "eo" => &self.eo,
            "pt" => &self.pt,
            _ => unreachable!("bit family"),
        }
    }
}

/// A full assignment of the six tables of the plaintext descriptor plus the public values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Aes128GcmPtTrace {
    /// The tables `aes`, `sbox`, `gh` and the statement `(iv, X, tag)` of the tag check.
    pub tag: Aes128GcmTrace,
    pub rk: Vec<RkRow>,
    /// `me0 ..= me15` of `csb`, per row.
    pub csb: Vec<[Fp; 16]>,
    pub ctr: Vec<CtrRow>,
    /// The number `n` of counter blocks the shape selects (`ctr` may have more rows).
    pub ctr_blocks: usize,
    /// The public ciphertext.
    pub ct: Vec<u8>,
    /// The public disclosure: `disclosure[b] = Some(v)` claims plaintext byte `b` is `v`.
    pub disclosure: Vec<Option<u8>>,
}

impl Aes128GcmPtTrace {
    /// The plaintext the witness commits to: byte `b` is byte `b % 16` of `pt` on row
    /// `16 (b / 16) + 10` of `ctr` (`ptOf` in `Dsig.Emit.Aes128GcmPtGctr`).
    pub fn plaintext(&self) -> Vec<u8> {
        (0..self.ct.len()).map(|b| self.ctr[CTR_STEPS * (b / 16) + LAST_ROUND].pt[b % 16]).collect()
    }

    /// Reset every multiplicity column to the number of selected source rows whose tuple equals
    /// the row's target tuple, for the trace as it stands, in all six tables.
    pub fn count_multiplicities(&mut self) {
        self.tag.count_multiplicities();
        let sbox = sbox_table();
        for row in &mut self.rk {
            (row.mra, row.mr0, row.mrc) = (Fp::ZERO, Fp::ZERO, Fp::ZERO);
        }
        self.csb.iter_mut().for_each(|row| *row = [Fp::ZERO; 16]);
        self.ctr.iter_mut().for_each(|row| row.mch = Fp::ZERO);

        // `rk_r0` (row 0) and `rk_rnd` (rows 1..=10) of `aes`: `(r, k)` against `(idx, rk)`.
        for r in 0..=LAST_ROUND {
            if self.rk[r].rk == fp_bytes(&self.tag.aes[r].k) {
                *(if r == 0 { &mut self.rk[r].mr0 } else { &mut self.rk[r].mra }) += Fp::ONE;
            }
        }
        // `ctr_k`, the S-box pulls `sb_e*` and `ctr_chain` select rows of the first `n` blocks.
        for c in 0..self.ctr_blocks {
            for r in 0..=LAST_ROUND {
                let at = CTR_STEPS * c + r;
                let row = self.ctr[at];
                if self.rk[r].rk == fp_bytes(&row.k) {
                    self.rk[r].mrc += Fp::ONE;
                }
                if r >= 1 {
                    for i in 0..16 {
                        let x = row.es[i].value();
                        if x < 256 && sbox[x as usize] == row.et[i] {
                            self.csb[x as usize][i] += Fp::ONE;
                        }
                    }
                    if row.es == fp_bytes(&self.ctr[at - 1].eo) {
                        self.ctr[at - 1].mch += Fp::ONE;
                    }
                }
            }
        }
    }
}

/// A pinned plaintext descriptor and its shape.
pub struct Aes128GcmPtCircuit {
    desc: PiopDescriptor,
    tag: &'static Aes128GcmCircuit,
    ctr_blocks: usize,
    ctr_rows: usize,
}

impl Aes128GcmPtCircuit {
    /// The circuit for GHASH inputs of `blocks` blocks.
    pub fn for_blocks(blocks: usize) -> Result<&'static Self, Aes128GcmError> {
        static M2: OnceLock<Aes128GcmPtCircuit> = OnceLock::new();
        static M4: OnceLock<Aes128GcmPtCircuit> = OnceLock::new();
        static M7: OnceLock<Aes128GcmPtCircuit> = OnceLock::new();
        let (cell, pinned, ctr_blocks) = match blocks {
            2 => (&M2, Pinned::Aes128GcmPtM2N1, 1),
            4 => (&M4, Pinned::Aes128GcmPtM4N1, 1),
            7 => (&M7, Pinned::Aes128GcmPtM7N4, 4),
            _ => return Err(Aes128GcmError::UnsupportedBlocks(blocks)),
        };
        let tag = Aes128GcmCircuit::for_blocks(blocks)?;
        Ok(cell.get_or_init(|| Self::load(pinned, tag, ctr_blocks)))
    }

    /// The circuit for the GHASH block count of `(aad, ct)`, if its `ctr` table holds `ct`.
    pub fn for_message(aad: &[u8], ct: &[u8]) -> Result<&'static Self, Aes128GcmError> {
        let c = Self::for_blocks(ghash_blocks(aad, ct))?;
        c.check_ct(ct)?;
        Ok(c)
    }

    fn load(pinned: Pinned, tag: &'static Aes128GcmCircuit, ctr_blocks: usize) -> Self {
        let desc = pinned.load();
        let rows = |name: &str| desc.table(name).unwrap_or_else(|| panic!("table {name}")).1.rows();
        assert_eq!(
            (rows(AES_TABLE), rows(SBOX_TABLE), rows(GH_TABLE), rows(RK_TABLE), rows(CSB_TABLE)),
            (AES_ROWS, 256, tag.gh_rows(), RK_ROWS, 256),
            "table sizes of the tag check, rk and csb"
        );
        let ctr_rows = rows(CTR_TABLE);
        assert!(CTR_STEPS * ctr_blocks <= ctr_rows && ctr_rows < 2 * CTR_STEPS * ctr_blocks, "ctr holds exactly {ctr_blocks} blocks");
        let (_, ctr) = desc.table(CTR_TABLE).expect("ctr table");
        let bits = CTR_BIT_FAMILIES.iter().all(|w| (0..128).all(|n| ctr.column(&format!("{w}{n}")).is_some()));
        let bytes = ["es", "cx", "cm", "dm", "dp"].iter().all(|w| (0..16).all(|i| ctr.column(&format!("{w}{i}")).is_some()));
        assert!(bits && bytes, "descriptor matches the AES-128-GCM plaintext layout");
        Self { desc, tag, ctr_blocks, ctr_rows }
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    /// The number `m` of GHASH blocks.
    pub fn blocks(&self) -> usize {
        self.tag.blocks()
    }

    /// The number `n` of counter blocks `ctr` encrypts.
    pub fn ctr_blocks(&self) -> usize {
        self.ctr_blocks
    }

    /// Rows of `ctr` (a power of two, at least `16 n`).
    pub fn ctr_rows(&self) -> usize {
        self.ctr_rows
    }

    /// `(table, rows)` for every table.
    pub fn table_rows(&self) -> Vec<(&str, usize)> {
        self.desc.tables().iter().map(|t| (t.name(), t.rows())).collect()
    }

    fn check_ct(&self, ct: &[u8]) -> Result<(), Aes128GcmError> {
        let message = ct.len().div_ceil(16);
        if message <= self.ctr_blocks { Ok(()) } else { Err(Aes128GcmError::CiphertextBlocks { circuit: self.ctr_blocks, message }) }
    }

    fn check_disclosure(ct: &[u8], disclosure: &[Option<u8>]) -> Result<(), Aes128GcmError> {
        if disclosure.len() <= ct.len() {
            Ok(())
        } else {
            Err(Aes128GcmError::DisclosureLength { disclosure: disclosure.len(), ciphertext: ct.len() })
        }
    }

    /// The honest assignment for `key` and the statement `(iv, aad, ct)`, with the plaintext
    /// `ct XOR keystream` and the public disclosure `disclosure` (which the plaintext need not
    /// match: a wrong claim is a failing gate, not an error here).
    pub fn trace(
        &self,
        key: &[u8; 16],
        iv: &[u8; 12],
        aad: &[u8],
        ct: &[u8],
        disclosure: &[Option<u8>],
    ) -> Result<Aes128GcmPtTrace, Aes128GcmError> {
        let tag = self.tag.trace(key, iv, aad, ct)?;
        self.check_ct(ct)?;
        Self::check_disclosure(ct, disclosure)?;
        let counters: Vec<u32> = (0..self.ctr_blocks as u32).map(|c| c + 2).collect();
        Ok(self.trace_with(tag, Aes128::new(key).round_keys(), iv, ct, disclosure, &counters))
    }

    /// The tag-check tables `tag` plus `rk` holding `round_keys` and `ctr` encrypting the
    /// counter block `iv || [counters[c]]_32` in block `c` under `round_keys`, with the plaintext
    /// `ct XOR` that keystream on present bytes and `0` elsewhere. It is the honest assignment
    /// exactly when `tag` is, `round_keys` is its key schedule and `counters[c] = c + 2`.
    ///
    /// Panics unless `counters` has one entry per counter block and `ct` fits them.
    pub fn trace_with(
        &self,
        tag: Aes128GcmTrace,
        round_keys: &[[u8; 16]; 11],
        iv: &[u8; 12],
        ct: &[u8],
        disclosure: &[Option<u8>],
        counters: &[u32],
    ) -> Aes128GcmPtTrace {
        assert_eq!(counters.len(), self.ctr_blocks, "one counter per block");
        assert!(ct.len() <= 16 * self.ctr_blocks, "ciphertext of at most {} blocks", self.ctr_blocks);
        let sbox = sbox_table();
        let mut rk = vec![RkRow::default(); RK_ROWS];
        for (r, row) in rk.iter_mut().enumerate().take(LAST_ROUND + 1) {
            row.rk = fp_bytes(&round_keys[r]);
        }
        let mut ctr = vec![CtrRow::default(); self.ctr_rows];
        for (c, &counter) in counters.iter().enumerate() {
            let base = CTR_STEPS * c;
            let mut block = [0u8; 16];
            block[..12].copy_from_slice(iv);
            block[12..].copy_from_slice(&counter.to_be_bytes());
            let mut state: [u8; 16] = core::array::from_fn(|i| block[i] ^ round_keys[0][i]);
            for r in 0..=LAST_ROUND {
                let row = &mut ctr[base + r];
                row.k = round_keys[r];
                if r >= 1 {
                    row.es = fp_bytes(&state);
                    row.et = state.map(|b| sbox[b as usize]);
                    row.ed = d_of(&row.et);
                    state = round_out(&row.et, &row.ed, &row.k, r == LAST_ROUND);
                }
                row.eo = state;
            }
            let last = &mut ctr[base + LAST_ROUND];
            last.pt = core::array::from_fn(|i| ct.get(base + i).map_or(0, |b| b ^ state[i]));
        }
        let mut tr = Aes128GcmPtTrace {
            tag,
            rk,
            csb: vec![[Fp::ZERO; 16]; 256],
            ctr,
            ctr_blocks: self.ctr_blocks,
            ct: ct.to_vec(), disclosure: disclosure.to_vec() };
        tr.count_multiplicities();
        tr
    }

    /// The public columns of the statement `(iv, X, tag, ct, disclosure)`.
    fn public_columns(
        &self,
        iv: &[u8; 12],
        x: &[u8],
        tag: &[u8; 16],
        ct: &[u8],
        disclosure: &[Option<u8>],
    ) -> Vec<(&'static str, String, Vec<Fp>)> {
        let mut cols = tag_public_columns(self.tag.gh_rows(), iv, x, tag);
        let zero = || vec![Fp::ZERO; self.ctr_rows];
        for n in 0..96 {
            let mut col = zero();
            for c in 0..self.ctr_blocks {
                col[CTR_STEPS * c] = bit_fp((iv[n / 8] >> (n % 8)) & 1 == 1);
            }
            cols.push((CTR_TABLE, format!("iv{n}"), col));
        }
        for i in 0..16 {
            let (mut cx, mut cm, mut dm, mut dp) = (zero(), zero(), zero(), zero());
            for c in 0..self.ctr_blocks {
                let (row, b) = (CTR_STEPS * c + LAST_ROUND, 16 * c + i);
                cx[row] = Fp::new(ct.get(b).copied().unwrap_or(0) as u64);
                cm[row] = bit_fp(b < ct.len());
                let v = disclosure.get(b).copied().flatten();
                dm[row] = bit_fp(v.is_some());
                dp[row] = Fp::new(v.unwrap_or(0) as u64);
            }
            cols.push((CTR_TABLE, format!("cx{i}"), cx));
            cols.push((CTR_TABLE, format!("cm{i}"), cm));
            cols.push((CTR_TABLE, format!("dm{i}"), dm));
            cols.push((CTR_TABLE, format!("dp{i}"), dp));
        }
        cols
    }

    /// Fill every committed and public column from `tr` (which need not be honest).
    pub fn witness(&self, tr: &Aes128GcmPtTrace) -> Witness<'_> {
        assert_eq!((tr.rk.len(), tr.csb.len(), tr.ctr.len()), (RK_ROWS, 256, self.ctr_rows), "one entry per row");
        assert_eq!(tr.tag.x.len(), 16 * self.blocks(), "GHASH input of {} blocks", self.blocks());
        let mut wit = Witness::new(&self.desc);
        let mut put = |table: &str, name: String, v: Vec<Fp>| wit.set(table, &name, v).expect("column");
        put_tag_columns(&mut put, &tr.tag);

        for i in 0..16 {
            put(RK_TABLE, format!("rk{i}"), tr.rk.iter().map(|r| r.rk[i]).collect());
            put(CSB_TABLE, format!("me{i}"), tr.csb.iter().map(|r| r[i]).collect());
        }
        put(RK_TABLE, "mra".into(), tr.rk.iter().map(|r| r.mra).collect());
        put(RK_TABLE, "mr0".into(), tr.rk.iter().map(|r| r.mr0).collect());
        put(RK_TABLE, "mrc".into(), tr.rk.iter().map(|r| r.mrc).collect());

        for family in CTR_BIT_FAMILIES {
            for n in 0..128 {
                put(CTR_TABLE, format!("{family}{n}"), tr.ctr.iter().map(|r| bit_fp((r.bits(family)[n / 8] >> (n % 8)) & 1 == 1)).collect());
            }
        }
        for i in 0..16 {
            put(CTR_TABLE, format!("es{i}"), tr.ctr.iter().map(|r| r.es[i]).collect());
        }
        put(CTR_TABLE, "mch".into(), tr.ctr.iter().map(|r| r.mch).collect());

        for (table, name, v) in self.public_columns(&tr.tag.iv, &tr.tag.x, &tr.tag.tag, &tr.ct, &tr.disclosure) {
            put(table, name, v);
        }
        wit
    }

    /// The statement `(iv, aad, ct, tag, disclosure)` as the verifier's public columns.
    pub fn public_inputs(
        &self,
        iv: &[u8; 12],
        aad: &[u8],
        ct: &[u8],
        tag: &[u8; 16],
        disclosure: &[Option<u8>],
    ) -> Result<PublicInputs<'_>, Aes128GcmError> {
        let x = ghash_input(aad, ct);
        self.tag.check_blocks(&x)?;
        self.check_ct(ct)?;
        Self::check_disclosure(ct, disclosure)?;
        let mut p = PublicInputs::new(&self.desc);
        for (table, name, v) in self.public_columns(iv, &x, tag, ct, disclosure) {
            p.set(table, &name, v).expect("public column");
        }
        Ok(p)
    }

    /// Prove an arbitrary (possibly dishonest) assignment.
    pub fn prove_trace(&self, tr: &Aes128GcmPtTrace, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) = prove_zk(&self.witness(tr), rng, &mut Transcript::new(PT_PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(
        &self,
        iv: &[u8; 12],
        aad: &[u8],
        ct: &[u8],
        tag: &[u8; 16],
        disclosure: &[Option<u8>],
        proof: &ZkPiopProof,
    ) -> Result<(), Aes128GcmError> {
        let public = self.public_inputs(iv, aad, ct, tag, disclosure)?;
        verify_zk_closed(&public, proof, &mut Transcript::new(PT_PROTOCOL)).map_err(Aes128GcmError::Verify)
    }
}

/// The disclosure of the bytes of `pt` at `positions`, as the statement carries it.
pub fn disclose(pt: &[u8], positions: &[usize]) -> Result<Vec<Option<u8>>, Aes128GcmError> {
    if let Some(&p) = positions.iter().find(|&&p| p >= pt.len()) {
        return Err(Aes128GcmError::DisclosureLength { disclosure: p.saturating_add(1), ciphertext: pt.len() });
    }
    let len = positions.iter().map(|&p| p + 1).max().unwrap_or(0);
    let mut d = vec![None; len];
    for &p in positions {
        d[p] = Some(pt[p]);
    }
    Ok(d)
}

/// HVZK proof that the prover knows a key under which `(iv, aad, ct)` has the returned tag, and
/// that the plaintext `gctr key iv ct` has the returned bytes at `positions`. Returns the proof,
/// the tag and the disclosure.
pub fn prove_plaintext(
    key: &[u8; 16],
    iv: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    positions: &[usize],
    rng: &mut XofRng,
) -> Result<(ZkPiopProof, [u8; 16], Vec<Option<u8>>), Aes128GcmError> {
    let c = Aes128GcmPtCircuit::for_message(aad, ct)?;
    let mut tr = c.trace(key, iv, aad, ct, &[])?;
    tr.disclosure = disclose(&tr.plaintext(), positions)?;
    Ok((c.prove_trace(&tr, rng), tr.tag.tag, tr.disclosure))
}

/// Check a proof that the committed key (`keyOf`) gives `(iv, aad, ct)` the tag `tag` and that
/// the committed plaintext (`ptOf`, equal to `gctr keyOf iv ct`) has byte `v` wherever
/// `disclosure` holds `Some(v)`. A disclosure longer than `ct` is refused before the proof is read.
pub fn verify_plaintext(
    iv: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    disclosure: &[Option<u8>],
    proof: &ZkPiopProof,
) -> Result<(), Aes128GcmError> {
    Aes128GcmPtCircuit::for_message(aad, ct)?.verify(iv, aad, ct, tag, disclosure, proof)
}

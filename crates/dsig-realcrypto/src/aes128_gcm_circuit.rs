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
                    let (t, d) = (blk.t, blk.d);
                    state = core::array::from_fn(|i| {
                        if r < LAST_ROUND {
                            gf256_mul(d[i], 2) ^ col_byte(&t, i, 1) ^ col_byte(&t, i, 2) ^ col_byte(&t, i, 3) ^ k[i]
                        } else {
                            col_byte(&t, i, 0) ^ k[i]
                        }
                    });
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
        let mut xb = vec![Fp::ZERO; self.gh_rows];
        for (r, slot) in xb.iter_mut().enumerate().take(8 * x.len()) {
            *slot = Fp::new(((x[r / 8] >> (7 - r % 8)) & 1) as u64);
        }
        cols.push((GH_TABLE, "xb".to_string(), xb));
        cols
    }

    /// Fill every committed and public column from `tr` (which need not be honest).
    pub fn witness(&self, tr: &Aes128GcmTrace) -> Witness<'_> {
        assert_eq!((tr.aes.len(), tr.sbox.len(), tr.gh.len()), (AES_ROWS, 256, self.gh_rows), "one entry per row");
        assert_eq!(tr.x.len(), 16 * self.blocks, "GHASH input of {} blocks", self.blocks);
        let mut wit = Witness::new(&self.desc);
        let mut put = |table: &str, name: String, v: Vec<Fp>| wit.set(table, &name, v).expect("column");
        let fp = |b: bool| Fp::new(b as u64);

        for family in AES_BIT_FAMILIES {
            for n in 0..128 {
                put(AES_TABLE, format!("{family}{n}"), tr.aes.iter().map(|r| fp((r.bits(family)[n / 8] >> (n % 8)) & 1 == 1)).collect());
            }
        }
        for n in 0..32 {
            put(AES_TABLE, format!("g{n}"), tr.aes.iter().map(|r| fp((r.g[n / 8] >> (n % 8)) & 1 == 1)).collect());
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
                put(GH_TABLE, format!("{family}{k}"), tr.gh.iter().map(|r| fp((r.bits(family) >> (127 - k)) & 1 == 1)).collect());
            }
        }
        for b in 0..16 {
            put(GH_TABLE, format!("z{b}"), tr.gh.iter().map(|r| r.z[b]).collect());
            put(GH_TABLE, format!("vn{b}"), tr.gh.iter().map(|r| r.vn[b]).collect());
        }
        put(GH_TABLE, "mch".into(), tr.gh.iter().map(|r| r.mch).collect());
        put(GH_TABLE, "mnb".into(), tr.gh.iter().map(|r| r.mnb).collect());
        put(GH_TABLE, "mfs".into(), tr.gh.iter().map(|r| r.mfs).collect());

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

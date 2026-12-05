//! HVZK proof of one SHA-256 compression: the prover knows a 512-bit block `M` with
//! `compress(H_in, M) = H_out`, for public `H_in`, `H_out`.
//!
//! The constraint system is `Dsig.Emit.RealCrypto.compileSha256CompressDescriptor 7`, loaded under
//! its pin ([`crate::pinned`]): one 128-row table `round`, rows `0..=63` the rounds (with the message
//! schedule in the same rows), row `64` the feed-forward `H_out = H_in + V_64`, rows `65..128`
//! padding that no committed value can activate. The block, the schedule and every working
//! variable stay private; only `H_in` and `H_out` (public columns `hin_i`, `hout_i`, set on row
//! `64`) are part of the statement.
//!
//! `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound` (Lean) proves that any assignment satisfying
//! the descriptor (`Sat`, the exact constraint relation) with these public columns comes with a
//! block that compresses `H_in` to `H_out`. [`verify`] runs `dsig_piop::verify_zk`, a PIOP for
//! `Sat` with its own soundness error (zerocheck and LogUp/LinMem fingerprints over `Ext5`, WHIR
//! openings); an accepting proof implies the FIPS relation only through that PIOP's soundness,
//! which is not mechanised in Lean.

use std::sync::OnceLock;

use crate::pinned::Pinned;
use crate::sha256::{CompressionTrace, K, big_sigma0, big_sigma1, ch, compress_trace, maj, small_sigma0, small_sigma1};
use dsig_field::Fp;
use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

pub const PROTOCOL: &[u8] = b"dsig-realcrypto/sha256-compress";

/// The table holding every row.
pub const TABLE: &str = "round";

/// Row of the feed-forward `H_out = H_in + V_64`.
pub const FIN_ROW: usize = 64;

/// The committed contents of one row of `round`. Bit-decomposed words are `u32`; the other
/// columns are field elements, so a forger can put any value there.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Row {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub e: u32,
    pub f: u32,
    pub g: u32,
    pub w: u32,
    pub wm2: u32,
    pub wm15: u32,
    pub d: Fp,
    pub h: Fp,
    pub wm7: Fp,
    pub wm16: Fp,
    pub anew: Fp,
    pub enew: Fp,
    /// Carry of `anew` (3 bits).
    pub ca: u8,
    /// Carry of `enew` (3 bits).
    pub ce: u8,
    /// Carry of the schedule word `w` (2 bits).
    pub cw: u8,
    /// Feed-forward carries, bit `i` for word `i`.
    pub cf: u8,
}

/// A full assignment of `round`: committed rows plus the public chaining values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sha256Trace {
    pub rows: Vec<Row>,
    pub h_in: [u32; 8],
    pub h_out: [u32; 8],
}

/// The pinned descriptor.
pub struct Sha256Circuit {
    desc: PiopDescriptor,
    rows: usize,
}

const BIT_WORDS: [&str; 9] = ["a", "b", "c", "e", "f", "g", "w", "wm2", "wm15"];
const CARRIES: [(&str, usize); 4] = [("ca", 3), ("ce", 3), ("cw", 2), ("cf", 8)];

fn fp32(x: u32) -> Fp {
    Fp::new(x as u64)
}

impl Row {
    fn word(&self, name: &str) -> u32 {
        match name {
            "a" => self.a,
            "b" => self.b,
            "c" => self.c,
            "e" => self.e,
            "f" => self.f,
            "g" => self.g,
            "w" => self.w,
            "wm2" => self.wm2,
            "wm15" => self.wm15,
            _ => unreachable!("bit word"),
        }
    }

    fn carry(&self, name: &str) -> u8 {
        match name {
            "ca" => self.ca,
            "ce" => self.ce,
            "cw" => self.cw,
            "cf" => self.cf,
            _ => unreachable!("carry"),
        }
    }

    fn value(&self, name: &str) -> Fp {
        match name {
            "d" => self.d,
            "h" => self.h,
            "wm7" => self.wm7,
            "wm16" => self.wm16,
            "anew" => self.anew,
            "enew" => self.enew,
            _ => unreachable!("value column"),
        }
    }

    fn set_state(&mut self, v: &[u32; 8]) {
        let [a, b, c, d, e, f, g, h] = *v;
        (self.a, self.b, self.c, self.d, self.e, self.f, self.g, self.h) = (a, b, c, fp32(d), e, f, g, fp32(h));
    }
}

impl Sha256Circuit {
    pub fn get() -> &'static Self {
        static CIRCUIT: OnceLock<Sha256Circuit> = OnceLock::new();
        CIRCUIT.get_or_init(|| {
            let desc = Pinned::Sha256Compress.load();
            let (_, t) = desc.table(TABLE).expect("round table");
            let rows = t.rows();
            assert!(rows > FIN_ROW, "descriptor has a feed-forward row");
            let bits = BIT_WORDS.iter().all(|w| (0..32).all(|j| t.column(&format!("{w}{j}")).is_some()));
            let io = (0..8).all(|i| t.column(&format!("hin{i}")).is_some() && t.column(&format!("hout{i}")).is_some());
            assert!(bits && io, "descriptor shape matches the SHA-256 compression layout");
            Self { desc, rows }
        })
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The honest assignment for `compress(h_in, block)`.
    pub fn trace(&self, h_in: &[u32; 8], block: &[u8; 64]) -> Sha256Trace {
        self.trace_of(&compress_trace(h_in, block))
    }

    /// The honest assignment for a reference trace.
    pub fn trace_of(&self, ct: &CompressionTrace) -> Sha256Trace {
        let w = &ct.w;
        let mut rows = vec![Row::default(); self.rows];
        for (t, row) in rows.iter_mut().enumerate().take(64) {
            let v = &ct.vars[t];
            row.set_state(v);
            row.w = w[t];
            let t1 = v[7] as u64 + big_sigma1(v[4]) as u64 + ch(v[4], v[5], v[6]) as u64 + K[t] as u64 + w[t] as u64;
            let t2 = big_sigma0(v[0]) as u64 + maj(v[0], v[1], v[2]) as u64;
            let (e_sum, a_sum) = (v[3] as u64 + t1, t1 + t2);
            row.enew = Fp::new(e_sum & 0xffff_ffff);
            row.anew = Fp::new(a_sum & 0xffff_ffff);
            row.ce = (e_sum >> 32) as u8;
            row.ca = (a_sum >> 32) as u8;
            debug_assert_eq!((row.anew.value() as u32, row.enew.value() as u32), (ct.vars[t + 1][0], ct.vars[t + 1][4]));
            if t >= 16 {
                row.wm2 = w[t - 2];
                row.wm7 = fp32(w[t - 7]);
                row.wm15 = w[t - 15];
                row.wm16 = fp32(w[t - 16]);
                let s = small_sigma1(w[t - 2]) as u64 + w[t - 7] as u64 + small_sigma0(w[t - 15]) as u64 + w[t - 16] as u64;
                row.cw = (s >> 32) as u8;
            }
        }
        let fin = &mut rows[FIN_ROW];
        fin.set_state(&ct.vars[64]);
        fin.cf = (0..8).map(|i| (((ct.h_in[i] as u64 + ct.vars[64][i] as u64) >> 32) as u8) << i).sum();
        Sha256Trace { rows, h_in: ct.h_in, h_out: ct.h_out }
    }

    fn io_column(&self, x: u32) -> Vec<Fp> {
        let mut v = vec![Fp::ZERO; self.rows];
        v[FIN_ROW] = fp32(x);
        v
    }

    /// Fill every committed and public column from `tr` (which need not be honest).
    pub fn witness(&self, tr: &Sha256Trace) -> Witness<'_> {
        assert_eq!(tr.rows.len(), self.rows, "one entry per row");
        let mut wit = Witness::new(&self.desc);
        let mut put = |name: String, v: Vec<Fp>| wit.set(TABLE, &name, v).expect("column");
        for word in BIT_WORDS {
            for j in 0..32 {
                put(format!("{word}{j}"), tr.rows.iter().map(|r| Fp::new(((r.word(word) >> j) & 1) as u64)).collect());
            }
        }
        for (carry, n) in CARRIES {
            for j in 0..n {
                put(format!("{carry}{j}"), tr.rows.iter().map(|r| Fp::new(((r.carry(carry) >> j) & 1) as u64)).collect());
            }
        }
        for name in ["d", "h", "wm7", "wm16", "anew", "enew"] {
            put(name.to_string(), tr.rows.iter().map(|r| r.value(name)).collect());
        }
        for i in 0..8 {
            put(format!("hin{i}"), self.io_column(tr.h_in[i]));
            put(format!("hout{i}"), self.io_column(tr.h_out[i]));
        }
        wit
    }

    /// The statement `(H_in, H_out)` as the verifier's public columns.
    pub fn public_inputs(&self, h_in: &[u32; 8], h_out: &[u32; 8]) -> PublicInputs<'_> {
        let mut p = PublicInputs::new(&self.desc);
        for i in 0..8 {
            p.set(TABLE, &format!("hin{i}"), self.io_column(h_in[i])).expect("hin column");
            p.set(TABLE, &format!("hout{i}"), self.io_column(h_out[i])).expect("hout column");
        }
        p
    }

    /// Prove an arbitrary (possibly dishonest) assignment.
    pub fn prove_trace(&self, tr: &Sha256Trace, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) = prove_zk(&self.witness(tr), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(&self, h_in: &[u32; 8], h_out: &[u32; 8], proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        verify_zk_closed(&self.public_inputs(h_in, h_out), proof, &mut Transcript::new(PROTOCOL))
    }
}

/// HVZK proof of knowledge of `block` with `compress(h_in, block) = compress_trace(h_in, block).h_out`.
pub fn prove(h_in: &[u32; 8], block: &[u8; 64], rng: &mut XofRng) -> ZkPiopProof {
    let c = Sha256Circuit::get();
    c.prove_trace(&c.trace(h_in, block), rng)
}

/// Check a proof that some block compresses `h_in` to `h_out`.
pub fn verify(h_in: &[u32; 8], h_out: &[u32; 8], proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
    Sha256Circuit::get().verify(h_in, h_out, proof)
}

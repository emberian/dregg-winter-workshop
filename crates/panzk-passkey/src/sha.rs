//! A SHA-256 call of any byte length on the spine.
//!
//! One compression per block of the padded message, as in the vertical slice
//! (`crates/panzk-zkvm`), by one of two backends ([`ShaBackend`]):
//!
//! * `Fp`: the pinned compression descriptor of `dsig-realcrypto` (`Dsig.Emit.RealCrypto.Sound.
//!   sha256Compress_sound_block`) over `F_p`, with every block's `H_out` and, after the first, its
//!   `H_in` deferred to the table and bridged back by BitZ;
//! * `XorAnd`: the AND-constraint circuit of `panzk-xorand` (`PanZk.Zkvm.Sha256XorAnd.
//!   sha256_xorand_sound`) over `GF(2)` on one `2^15` segment per block, with no bridge.
//!
//! The wiring this module writes:
//!
//! * message schedule word `t` of block `b`, bit `j`, is bit `j % 8` of byte `64 b + 4 t + 3 -
//!   j / 8` of the padded message (FIPS 180-4 words are big-endian); a byte of the message is the
//!   table bit the caller names, a padding byte is a constant;
//! * block `b > 0` starts from block `b - 1`'s `H_out`;
//! * byte `d` of the digest (big-endian words of the last `H_out`) is the table bit the caller
//!   names;
//! * block 0 starts from the FIPS 180-4 initial value (`Fp`: a public input of the descriptor;
//!   `XorAnd`: constants of the wiring);
//! * (`Fp` only) every other row of the deferred columns is zero.
//!
//! The padding is FIPS 180-4 §5.1.1 for the call's fixed length, a constant of the wiring.

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{CompressionTrace, H0, hash_trace, pad};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Sha256Circuit, TABLE as SHA_TABLE};
use dsig_spine::piop::{PiopMap, PiopProver, PiopSpineProof, PiopVerifier};
use dsig_spine::wiring::Wiring;
use dsig_spine::{Layout, SpineProver, SpineVerifier};
use panzk_xorand::{XorAndCo, XorAndProof};

fn sha_width(_: &str, column: &str) -> usize {
    match column {
        "d" | "h" | "wm7" | "wm16" | "anew" | "enew" => 32,
        c if c.starts_with("hout") || c.starts_with("hin") => 32,
        _ => 1,
    }
}

/// How a call's compressions are proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShaBackend {
    /// The `F_p` descriptor of `dsig-realcrypto`, bridged by BitZ.
    Fp,
    /// The AND-constraint circuit of `panzk-xorand` over `GF(2)`.
    XorAnd,
}

/// The proof of one block's compression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShaProof {
    Fp(PiopSpineProof),
    XorAnd(XorAndProof),
}

impl ShaProof {
    pub fn byte_len(&self) -> usize {
        match self {
            ShaProof::Fp(p) => p.byte_len(),
            ShaProof::XorAnd(p) => p.byte_len(),
        }
    }
}

enum Imp {
    Fp(Vec<PiopMap>),
    /// The segment names, one per block.
    XorAnd(Vec<String>),
}

/// SHA-256 of a message of `len` bytes, proved on the spine.
pub struct ShaCall {
    len: usize,
    imp: Imp,
}

impl ShaCall {
    /// The call named `name` (its segments are `{name}{b}` or `{name}{b}/...`) on messages of
    /// `len` bytes.
    pub fn new(name: &str, len: usize, backend: ShaBackend) -> Result<Self, String> {
        let blocks = (len + 9).div_ceil(64);
        let imp = match backend {
            ShaBackend::Fp => {
                let sha = Sha256Circuit::get();
                let mut maps = Vec::with_capacity(blocks);
                for b in 0..blocks {
                    let mut cols: Vec<String> = (0..8).map(|i| format!("hout{i}")).collect();
                    if b > 0 {
                        cols.extend((0..8).map(|i| format!("hin{i}")));
                    }
                    let deferred: Vec<(&str, &str)> = cols.iter().map(|c| (SHA_TABLE, c.as_str())).collect();
                    maps.push(PiopMap::new(sha.descriptor(), &format!("{name}{b}"), &deferred, sha_width).map_err(|e| format!("{e:?}"))?);
                }
                Imp::Fp(maps)
            }
            ShaBackend::XorAnd => {
                let c = panzk_xorand::sha256();
                if (0..256).any(|j| c.output_wire(j).is_none()) {
                    return Err("an output of the SHA-256 circuit is not a single wire".into());
                }
                Imp::XorAnd((0..blocks).map(|b| format!("{name}{b}")).collect())
            }
        };
        Ok(Self { len, imp })
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn blocks(&self) -> usize {
        match &self.imp {
            Imp::Fp(maps) => maps.len(),
            Imp::XorAnd(names) => names.len(),
        }
    }

    pub fn segments(&self) -> Vec<(&str, usize)> {
        match &self.imp {
            Imp::Fp(maps) => maps.iter().flat_map(|m| m.segments()).collect(),
            Imp::XorAnd(names) => names.iter().map(|n| (n.as_str(), panzk_xorand::sha256().segment_vars())).collect(),
        }
    }

    fn co<'a>(&self, layout: &Layout, block: usize) -> Option<XorAndCo<'a>> {
        match &self.imp {
            Imp::XorAnd(names) => Some(XorAndCo::new(layout, &names[block], panzk_xorand::sha256()).expect("the call's segment")),
            Imp::Fp(_) => None,
        }
    }

    fn bit(&self, layout: &Layout, block: usize, column: &str, bit: usize, row: usize) -> usize {
        match &self.imp {
            Imp::Fp(maps) => maps[block].position(layout, SHA_TABLE, column, bit, row).expect("a column of the compression descriptor"),
            Imp::XorAnd(_) => unreachable!("F_p columns of an XOR-AND call"),
        }
    }

    /// Bit `j` of message word `W_t` (`t < 16`) of block `block`.
    fn w_bit(&self, layout: &Layout, block: usize, t: usize, j: usize) -> usize {
        match self.co(layout, block) {
            Some(co) => co.position(layout, panzk_xorand::sha256_block_wire(t, j)),
            None => self.bit(layout, block, &format!("w{j}"), 0, t),
        }
    }

    /// Bit `j` of word `i` of block `block`'s `H_in` (for `Fp`, only after block 0).
    fn hin_bit(&self, layout: &Layout, block: usize, i: usize, j: usize) -> usize {
        match self.co(layout, block) {
            Some(co) => co.position(layout, panzk_xorand::sha256_hin_wire(i, j)),
            None => self.bit(layout, block, &format!("hin{i}"), j, FIN_ROW),
        }
    }

    /// Bit `j` of word `i` of block `block`'s `H_out`.
    fn hout_bit(&self, layout: &Layout, block: usize, i: usize, j: usize) -> usize {
        match self.co(layout, block) {
            Some(co) => co.position(layout, panzk_xorand::sha256().output_wire(32 * i + j).expect("an output wire")),
            None => self.bit(layout, block, &format!("hout{i}"), j, FIN_ROW),
        }
    }

    /// The wiring of the call. `input(d, j)` is the table position of bit `j` of message byte `d`,
    /// `output(d, j)` that of bit `j` of digest byte `d`.
    pub fn wiring(&self, layout: &Layout, w: &mut Wiring, input: impl Fn(usize, usize) -> usize, output: impl Fn(usize, usize) -> usize) {
        let padded: Vec<u8> = pad(&vec![0u8; self.len]).concat();
        let rows = Sha256Circuit::get().rows();
        let fp = matches!(self.imp, Imp::Fp(_));
        let last = self.blocks() - 1;
        for b in 0..self.blocks() {
            for t in 0..16 {
                for j in 0..32 {
                    let p = self.w_bit(layout, b, t, j);
                    let d = 64 * b + 4 * t + 3 - j / 8;
                    if d < self.len {
                        w.equal(p, input(d, j % 8));
                    } else {
                        w.fix(p, (padded[d] >> (j % 8)) & 1 == 1);
                    }
                }
            }
            for i in 0..8 {
                for j in 0..32 {
                    if fp {
                        let (hout, hin) = (format!("hout{i}"), format!("hin{i}"));
                        for row in (0..rows).filter(|&r| r != FIN_ROW) {
                            w.fix(self.bit(layout, b, &hout, j, row), false);
                            if b > 0 {
                                w.fix(self.bit(layout, b, &hin, j, row), false);
                            }
                        }
                    }
                    if b > 0 {
                        w.equal(self.hin_bit(layout, b, i, j), self.hout_bit(layout, b - 1, i, j));
                    } else if !fp {
                        w.fix(self.hin_bit(layout, 0, i, j), (H0[i] >> j) & 1 == 1);
                    }
                    if b == last {
                        w.equal(self.hout_bit(layout, b, i, j), output(4 * i + 3 - j / 8, j % 8));
                    }
                }
            }
        }
    }

    /// The compressions of an honest call on `msg`.
    pub fn compressions(&self, msg: &[u8]) -> Result<Vec<CompressionTrace>, String> {
        if msg.len() != self.len {
            return Err(format!("the message has {} bytes, the call {}", msg.len(), self.len));
        }
        Ok(hash_trace(msg))
    }

    /// Write the given compressions, honest or not, into the table. For `XorAnd` the wires are
    /// the circuit evaluated on each compression's `H_in` and block; its `vars` and `h_out` are
    /// not read.
    pub fn fill(&self, layout: &Layout, compressions: &[CompressionTrace], words: &mut [u64]) -> Result<(), String> {
        if compressions.len() != self.blocks() {
            return Err("one compression per block".into());
        }
        match &self.imp {
            Imp::Fp(maps) => {
                let sha = Sha256Circuit::get();
                for (map, ct) in maps.iter().zip(compressions) {
                    map.fill(layout, &sha.witness(&sha.trace_of(ct)), words).map_err(|e| format!("{e:?}"))?;
                }
            }
            Imp::XorAnd(_) => {
                for (b, ct) in compressions.iter().enumerate() {
                    let m: [u32; 16] = ct.w[..16].try_into().expect("sixteen words");
                    let wires = panzk_xorand::sha256().eval(&panzk_xorand::sha256_inputs_words(&ct.h_in, &m));
                    self.co(layout, b).expect("xorand").fill(layout, &wires, words);
                }
            }
        }
        Ok(())
    }

    pub fn prove(
        &self,
        p: &mut SpineProver,
        compressions: &[CompressionTrace],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Vec<ShaProof>, String> {
        let mut out = Vec::with_capacity(self.blocks());
        match &self.imp {
            Imp::Fp(maps) => {
                let sha = Sha256Circuit::get();
                for (map, ct) in maps.iter().zip(compressions) {
                    let witness = sha.witness(&sha.trace_of(ct));
                    out.push(ShaProof::Fp(p.run(&PiopProver { map, witness: &witness }, rng, t).map_err(|e| format!("{e:?}"))?));
                }
            }
            Imp::XorAnd(_) => {
                let layout = p.layout().clone();
                for b in 0..self.blocks() {
                    let co = self.co(&layout, b).expect("xorand");
                    out.push(ShaProof::XorAnd(p.run(&co, rng, t).map_err(|e| format!("{e:?}"))?));
                }
            }
        }
        Ok(out)
    }

    pub fn verify(&self, v: &mut SpineVerifier, proofs: &[ShaProof], t: &mut BinTranscript) -> Result<(), String> {
        if proofs.len() != self.blocks() {
            return Err("one proof per block".into());
        }
        let layout = v.layout().clone();
        for (b, sp) in proofs.iter().enumerate() {
            match (&self.imp, sp) {
                (Imp::Fp(maps), ShaProof::Fp(sp)) => {
                    // Block 0 starts from the FIPS 180-4 initial value; a later block's `H_in` is
                    // deferred and chained by the wiring, so the value given here is not read.
                    let public = Sha256Circuit::get().public_inputs(if b == 0 { &H0 } else { &[0; 8] }, &[0; 8]);
                    v.run(&PiopVerifier { map: &maps[b], public: &public }, sp, t).map_err(|e| format!("{e:?}"))?;
                }
                (Imp::XorAnd(_), ShaProof::XorAnd(sp)) => {
                    v.run(&self.co(&layout, b).expect("xorand"), sp, t).map_err(|e| format!("{e:?}"))?;
                }
                _ => return Err("a proof of the other backend".into()),
            }
        }
        Ok(())
    }
}

//! A SHA-256 call of any byte length on the spine.
//!
//! One pinned compression descriptor of `dsig-realcrypto` (`Dsig.Emit.RealCrypto.Sound.
//! sha256Compress_sound_block`) per block of the padded message, as in the vertical slice
//! (`crates/panzk-zkvm`), with every block's `H_out` and, after the first, its `H_in` deferred to
//! the table. The wiring this module writes:
//!
//! * message schedule word `t` of block `b`, bit `j`, is bit `j % 8` of byte `64 b + 4 t + 3 -
//!   j / 8` of the padded message (FIPS 180-4 words are big-endian); a byte of the message is the
//!   table bit the caller names, a padding byte is a constant;
//! * block `b > 0` starts from block `b - 1`'s `H_out`;
//! * byte `d` of the digest (big-endian words of the last `H_out`) is the table bit the caller
//!   names;
//! * every other row of the deferred columns is zero.
//!
//! The padding is FIPS 180-4 §5.1.1 for the call's fixed length, a constant of the wiring.

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{CompressionTrace, H0, hash_trace, pad};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Sha256Circuit, TABLE as SHA_TABLE};
use dsig_spine::piop::{PiopMap, PiopProver, PiopSpineProof, PiopVerifier};
use dsig_spine::wiring::Wiring;
use dsig_spine::{Layout, SpineProver, SpineVerifier};

fn sha_width(_: &str, column: &str) -> usize {
    match column {
        "d" | "h" | "wm7" | "wm16" | "anew" | "enew" => 32,
        c if c.starts_with("hout") || c.starts_with("hin") => 32,
        _ => 1,
    }
}

/// SHA-256 of a message of `len` bytes, proved on the spine.
pub struct ShaCall {
    len: usize,
    maps: Vec<PiopMap>,
}

impl ShaCall {
    /// The call named `name` (its segments are `{name}{b}/...`) on messages of `len` bytes.
    pub fn new(name: &str, len: usize) -> Result<Self, String> {
        let sha = Sha256Circuit::get();
        let blocks = (len + 9).div_ceil(64);
        let mut maps = Vec::with_capacity(blocks);
        for b in 0..blocks {
            let mut cols: Vec<String> = (0..8).map(|i| format!("hout{i}")).collect();
            if b > 0 {
                cols.extend((0..8).map(|i| format!("hin{i}")));
            }
            let deferred: Vec<(&str, &str)> = cols.iter().map(|c| (SHA_TABLE, c.as_str())).collect();
            maps.push(PiopMap::new(sha.descriptor(), &format!("{name}{b}"), &deferred, sha_width).map_err(|e| format!("{e:?}"))?);
        }
        Ok(Self { len, maps })
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn blocks(&self) -> usize {
        self.maps.len()
    }

    pub fn segments(&self) -> Vec<(&str, usize)> {
        self.maps.iter().flat_map(|m| m.segments()).collect()
    }

    fn bit(&self, layout: &Layout, block: usize, column: &str, bit: usize, row: usize) -> usize {
        self.maps[block].position(layout, SHA_TABLE, column, bit, row).expect("a column of the compression descriptor")
    }

    /// The wiring of the call. `input(d, j)` is the table position of bit `j` of message byte `d`,
    /// `output(d, j)` that of bit `j` of digest byte `d`.
    pub fn wiring(&self, layout: &Layout, w: &mut Wiring, input: impl Fn(usize, usize) -> usize, output: impl Fn(usize, usize) -> usize) {
        let padded: Vec<u8> = pad(&vec![0u8; self.len]).concat();
        let rows = Sha256Circuit::get().rows();
        let last = self.blocks() - 1;
        for b in 0..self.blocks() {
            for t in 0..16 {
                for j in 0..32 {
                    let p = self.bit(layout, b, &format!("w{j}"), 0, t);
                    let d = 64 * b + 4 * t + 3 - j / 8;
                    if d < self.len {
                        w.equal(p, input(d, j % 8));
                    } else {
                        w.fix(p, (padded[d] >> (j % 8)) & 1 == 1);
                    }
                }
            }
            for i in 0..8 {
                let hout = format!("hout{i}");
                let hin = format!("hin{i}");
                for j in 0..32 {
                    for row in (0..rows).filter(|&r| r != FIN_ROW) {
                        w.fix(self.bit(layout, b, &hout, j, row), false);
                        if b > 0 {
                            w.fix(self.bit(layout, b, &hin, j, row), false);
                        }
                    }
                    if b > 0 {
                        w.equal(self.bit(layout, b, &hin, j, FIN_ROW), self.bit(layout, b - 1, &hout, j, FIN_ROW));
                    }
                    if b == last {
                        w.equal(self.bit(layout, b, &hout, j, FIN_ROW), output(4 * i + 3 - j / 8, j % 8));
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

    /// Write the given compressions, honest or not, into the table.
    pub fn fill(&self, layout: &Layout, compressions: &[CompressionTrace], words: &mut [u64]) -> Result<(), String> {
        if compressions.len() != self.blocks() {
            return Err("one compression per block".into());
        }
        let sha = Sha256Circuit::get();
        for (map, ct) in self.maps.iter().zip(compressions) {
            map.fill(layout, &sha.witness(&sha.trace_of(ct)), words).map_err(|e| format!("{e:?}"))?;
        }
        Ok(())
    }

    pub fn prove(
        &self,
        p: &mut SpineProver,
        compressions: &[CompressionTrace],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Vec<PiopSpineProof>, String> {
        let sha = Sha256Circuit::get();
        let mut out = Vec::with_capacity(self.blocks());
        for (map, ct) in self.maps.iter().zip(compressions) {
            let witness = sha.witness(&sha.trace_of(ct));
            out.push(p.run(&PiopProver { map, witness: &witness }, rng, t).map_err(|e| format!("{e:?}"))?);
        }
        Ok(out)
    }

    pub fn verify(&self, v: &mut SpineVerifier, proofs: &[PiopSpineProof], t: &mut BinTranscript) -> Result<(), String> {
        if proofs.len() != self.blocks() {
            return Err("one proof per block".into());
        }
        let sha = Sha256Circuit::get();
        for (b, (map, sp)) in self.maps.iter().zip(proofs).enumerate() {
            // Block 0 starts from the FIPS 180-4 initial value; a later block's `H_in` is deferred
            // and chained by the wiring, so the value given here is not read.
            let public = sha.public_inputs(if b == 0 { &H0 } else { &[0; 8] }, &[0; 8]);
            v.run(&PiopVerifier { map, public: &public }, sp, t).map_err(|e| format!("{e:?}"))?;
        }
        Ok(())
    }
}

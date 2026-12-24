//! A recursive certificate of one BLAKE3 chunk at an independently pinned
//! offset. Each successor consumes its predecessor proof and one block.
//! There is no native predecessor-validity decision in append_receipt.
use dsig_sheetpan::transition::{HashPort, State, Transition, TransitionPorts};
use dsig_slab::word_ops::{
    BitAndEntry, ShiftOp as S, WordLin as L, WordSystem, add32_pair_witness,
};
use panzk_xorand::blake3::{IV, MSG_PERMUTATION};
const DOMAIN: u64 = 0x424c4b3343484e4b;

fn hash(x: [u64; 8]) -> State {
    let mut s = [0u64; 25];
    s[..8].copy_from_slice(&x);
    s[8] = 0x1f;
    s[16] = 1 << 63;
    dsig_field::keccak::keccak_p(&mut s, 12);
    s[..4].try_into().unwrap()
}
fn pack(cv: [u32; 8]) -> State {
    core::array::from_fn(|i| cv[2 * i] as u64 | ((cv[2 * i + 1] as u64) << 32))
}
pub fn state(cv: [u32; 8], counter: u64, phase: u64) -> State {
    let c = pack(cv);
    hash([c[0], c[1], c[2], c[3], counter, phase, DOMAIN, 0])
}
pub struct Builder {
    pub words: Vec<u64>,
    pub rows: Vec<BitAndEntry>,
    hashes: Vec<HashPort>,
}
impl Builder {
    fn new() -> Self {
        Self {
            words: vec![],
            rows: vec![],
            hashes: vec![],
        }
    }
    fn input(&mut self, v: u64) -> usize {
        let i = self.words.len();
        self.words.push(v);
        i
    }
    fn linear(&mut self, l: L) -> usize {
        let i = self.input(l.eval(&self.words));
        self.rows.push(BitAndEntry {
            a: L::zero(),
            b: L::zero(),
            c: l.xor_with(&L::word(i)),
        });
        i
    }
    fn and(&mut self, a: L, b: L) -> usize {
        let i = self.input(a.eval(&self.words) & b.eval(&self.words));
        self.rows.push(BitAndEntry {
            a,
            b,
            c: L::word(i),
        });
        i
    }
    fn add(&mut self, a: usize, b: usize) -> usize {
        let (s, c) = add32_pair_witness(self.words[a], self.words[b]);
        let out = self.input(s);
        let carry = self.input(c);
        self.rows.extend(WordSystem::add32_pair(a, b, out, carry));
        out
    }
    fn xorrot(&mut self, a: usize, b: usize, r: u8) -> usize {
        let x = self.linear(L::word(a).xor_with(&L::word(b)));
        self.linear(L::shifted(x, S::Rotr32(r)))
    }
    fn digest(&mut self, inputs: [usize; 8]) -> [usize; 4] {
        let d = hash(inputs.map(|i| self.words[i]));
        let output = d.map(|v| self.input(v));
        self.hashes.push(HashPort {
            input: inputs.to_vec(),
            output: output.to_vec(),
        });
        output
    }
    fn g(
        &mut self,
        v: &mut [usize; 16],
        a: usize,
        b: usize,
        c: usize,
        d: usize,
        x: usize,
        y: usize,
    ) {
        v[a] = self.add(v[a], v[b]);
        v[a] = self.add(v[a], x);
        v[d] = self.xorrot(v[d], v[a], 16);
        v[c] = self.add(v[c], v[d]);
        v[b] = self.xorrot(v[b], v[c], 12);
        v[a] = self.add(v[a], v[b]);
        v[a] = self.add(v[a], y);
        v[d] = self.xorrot(v[d], v[a], 8);
        v[c] = self.add(v[c], v[d]);
        v[b] = self.xorrot(v[b], v[c], 7);
    }
}

pub fn build(
    cv: [u32; 8],
    counter: u64,
    phase: u64,
    block: [u32; 16],
) -> (Builder, [usize; 4], [usize; 4], [u32; 8]) {
    let mut b = Builder::new();
    let packed = pack(cv).map(|v| b.input(v));
    let counter = b.input(counter);
    let phase = b.input(phase);
    let dom = b.linear(L::from_const(DOMAIN));
    let zero = b.linear(L::zero());
    let input = b.digest([
        packed[0], packed[1], packed[2], packed[3], counter, phase, dom, zero,
    ]);
    // No transition beyond the sixteenth compression is admitted.
    b.rows.push(BitAndEntry {
        a: L::word(phase),
        b: L::from_const(!0xffff),
        c: L::zero(),
    });
    let next = b.linear(L::shifted(phase, S::Sll(1)));
    let start = b.and(L::word(phase), L::from_const(1));
    let last = b.and(L::word(phase), L::from_const(0x8000));
    let flags = b.linear(L::word(start).xor_with(&L::shifted(last, S::Srl(14))));
    let mut v = [0; 16];
    for i in 0..8 {
        v[i] = b.linear(L::shifted(
            packed[i / 2],
            S::LaneRot32 {
                src_hi: i % 2 != 0,
                dst_hi: false,
                rotr: 0,
                sll1: false,
            },
        ));
    }
    for i in 0..4 {
        v[8 + i] = b.linear(L::from_const(IV[i] as u64));
    }
    v[12] = b.linear(L::shifted(
        counter,
        S::LaneRot32 {
            src_hi: false,
            dst_hi: false,
            rotr: 0,
            sll1: false,
        },
    ));
    v[13] = b.linear(L::shifted(counter, S::Srl(32)));
    v[14] = b.linear(L::from_const(64));
    v[15] = flags;
    let mut m = block.map(|x| {
        let i = b.input(x as u64);
        b.rows.push(BitAndEntry {
            a: L::word(i),
            b: L::from_const(!0xffff_ffff),
            c: L::zero(),
        });
        i
    });
    for round in 0..7 {
        for (a, c) in [(0, 8), (1, 9), (2, 10), (3, 11)] {
            b.g(&mut v, a, a + 4, c, c + 4, m[2 * a], m[2 * a + 1]);
        }
        for (a, bb, c, d, k) in [
            (0, 5, 10, 15, 8),
            (1, 6, 11, 12, 10),
            (2, 7, 8, 13, 12),
            (3, 4, 9, 14, 14),
        ] {
            b.g(&mut v, a, bb, c, d, m[k], m[k + 1]);
        }
        if round < 6 {
            m = core::array::from_fn(|i| m[MSG_PERMUTATION[i]]);
        }
    }
    let out32: [usize; 8] =
        core::array::from_fn(|i| b.linear(L::word(v[i]).xor_with(&L::word(v[i + 8]))));
    let values = out32.map(|i| b.words[i] as u32);
    let out: [usize; 4] = core::array::from_fn(|i| {
        b.linear(L::word(out32[2 * i]).xor_with(&L::shifted(out32[2 * i + 1], S::Sll(32))))
    });
    let output = b.digest([out[0], out[1], out[2], out[3], counter, next, dom, zero]);
    (b, input, output, values)
}
pub fn register() -> Transition {
    let (b, input, output, _) = build(IV, 0, 1, [0; 16]);
    eprintln!(
        "words={} rows={} hashes={}",
        b.words.len(),
        b.rows.len(),
        b.hashes.len()
    );
    Transition::with_hashes(
        WordSystem::from_entries(b.words.len(), b.rows),
        TransitionPorts {
            input,
            output,
            lanes: 1,
        },
        &b.hashes,
    )
    .unwrap()
}

pub fn verify_chunk(
    wire: &[u8],
    offset: u64,
    cv: [u32; 8],
) -> Result<(), dsig_sheetpan::StepError> {
    if offset % 1024 != 0 {
        return Err(dsig_sheetpan::StepError::BadStatement("chunk offset"));
    }
    register()
        .verify(
            wire,
            state(IV, offset / 1024, 1),
            16,
            state(cv, offset / 1024, 1 << 16),
        )
        .map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn registration_is_independent_of_block_cv_and_counter() {
        let (a, ai, ao, _) = build(IV, 0, 1, [0; 16]);
        let (b, bi, bo, _) = build([0xabcdef01; 8], u64::MAX, 1 << 15, [u32::MAX; 16]);
        assert_eq!(ai, bi);
        assert_eq!(ao, bo);
        assert_eq!(a.rows, b.rows);
        assert_eq!(a.hashes, b.hashes);
        assert_eq!(a.words.len(), b.words.len());
    }

    #[test]
    fn phase_boundary_and_carry_equations_are_constraints() {
        for (phase, valid) in [(1, true), (1 << 15, true), (1 << 16, false)] {
            let (b, _, _, _) = build(IV, 3, phase, [u32::MAX; 16]);
            assert_eq!(b.rows.iter().all(|r| r.holds(&b.words)), valid);
        }
        let (b, _, _, _) = build(IV, 3, 1, [0x12345678; 16]);
        assert!(b.rows.iter().all(|r| r.holds(&b.words)));
        let mut words = b.words.clone();
        // A changed carry or computed output cannot be justified by the hashes.
        let mut refused = 0;
        for i in 40..words.len() - 4 {
            words[i] ^= 1;
            if !b.rows.iter().all(|r| r.holds(&words)) {
                refused += 1;
            }
            words[i] ^= 1;
        }
        assert!(refused > 1000);
    }
}

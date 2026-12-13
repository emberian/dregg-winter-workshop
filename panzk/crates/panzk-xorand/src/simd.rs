//! `B = 2^b` lanes of one step circuit on one segment, with a verifier independent of `B`.
//!
//! [`SimdXorAndCo`] proves that every lane of a segment satisfies the same [`Circuit`] (and that
//! chosen XOR forms of every lane are zero), with verifier work `O(|C| + 2^r + 2^s + b + r)` for
//! `r` row variables and `s` wire variables: nothing in it grows with `B` but the `b` outer rounds.
//!
//! **Layout.** Wire `x` of lane `l` is segment index `(x << b) | l`: the low `b` variables index
//! the lane, the high `s` the wire. For `b >= 6` the 64 lanes `64 j .. 64 j + 64` of wire `x` are
//! one `u64` of the table, so [`eval_simd_witness_words`] evaluates a row for 64 lanes per `^` /
//! `&` instruction and its output words *are* the segment.
//!
//! **Assertions.** Each form `F` in `asserts` adds an outer row `(a, b, c) = (0, 0, F)`, so the
//! zero-check enforces `F(w_l) = 0` in every lane: no [`dsig_slab::wiring::Wiring`] constant
//! per lane, and the verifier pays for `F` once.
//!
//! **Protocol.** With rows `0 .. R` the circuit's (`c_k = C_k(w) + w(out_k)`) followed by the
//! assertions, padded to `2^r`:
//!
//! 1. *Outer zero-check* over `(lane, row)`, `b + r` degree-3 rounds:
//!    `sum_{l, k} eq(tau, (l, k)) (a b + c) = 0`, ending at `(rho_lane, rho_row)` with
//!    `v_a, v_b, v_c`.
//! 2. *Rank-1 inner collapse.* Every `a(l, k) = A_k(w_l)` is affine in lane `l`'s wires with
//!    coefficients that do not depend on `l`, and `sum_l eq(rho_lane, l) = prod_j ((1 + rho_j) +
//!    rho_j) = 1`. So with `M(x) = m~(rho_lane, x)`,
//!
//!    ```text
//!    v_a + gamma v_b + gamma^2 v_c + K(rho_row) = sum_{x in {0,1}^s} W(x) M(x),
//!    W(x) = sum_k eq(rho_row, k) ([x in A_k] + gamma [x in B_k] + gamma^2 ([x in C_k] + [x = out_k]))
//!    ```
//!
//!    the one-lane identity of [`crate::XorAndCo`] at the folded wire vector `M`. The prover folds
//!    `M` in `O(B 2^s)`; the sumcheck runs `s` rounds, whatever `B` is. Its final value
//!    `M~(rho_wire) = m~(rho_lane, rho_wire)` is a claim on the segment at
//!    `(rho_lane, rho_wire)`.
//!
//! **Soundness** (argued, not mechanized): a failing `(lane, row)` survives `tau` with
//! `(b + r)/|E|`; the outer sumcheck adds `3 (b + r)/|E|`, `gamma` `2/|E|`, the inner `2 s/|E|`.

use dsig_binfield::poly::{eq_eval, eq_table};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::verify_rounds;
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::{Bits, Claim, CoProver, CoVerifier, Layout, SegId};

use crate::{Circuit, Lin, XorAndError, XorAndProof};

const LABEL: &[u8] = b"panzk-xorand/simd";
const LABEL_OUTER: &[u8] = b"panzk-xorand/simd/outer";
const LABEL_FINALS: &[u8] = b"panzk-xorand/simd/finals";
const LABEL_INNER: &[u8] = b"panzk-xorand/simd/inner";
const LABEL_VALUE: &[u8] = b"panzk-xorand/simd/value";

fn put_proof(outer: &[Vec<BinExt>], finals: &[BinExt; 3], inner: &[Vec<BinExt>], value: BinExt) -> Vec<u8> {
    let mut w = Writer::new();
    w.rounds(outer);
    w.exts(finals);
    w.rounds(inner);
    w.ext(value);
    w.finish()
}

#[allow(clippy::type_complexity)]
fn get_proof(bytes: &[u8]) -> Option<(Vec<Vec<BinExt>>, [BinExt; 3], Vec<Vec<BinExt>>, BinExt)> {
    let mut r = Reader::new(bytes);
    let outer = r.rounds()?;
    let finals: [BinExt; 3] = r.exts(3)?.try_into().ok()?;
    let inner = r.rounds()?;
    let value = r.ext()?;
    r.finish()?;
    Some((outer, finals, inner, value))
}

impl XorAndProof {
    /// `outer finals inner value` in the encoding of [`dsig_binfield::wire`].
    pub fn to_bytes(&self) -> Vec<u8> {
        put_proof(&self.outer, &self.finals, &self.inner, self.value)
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (outer, finals, inner, value) = get_proof(bytes)?;
        Some(Self { outer, finals, inner, value })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdXorAndProof {
    /// `b + r` degree-3 rounds over `(lane, row)`.
    pub outer: Vec<Vec<BinExt>>,
    /// `a~, b~, c~` at `(rho_lane, rho_row)`.
    pub finals: [BinExt; 3],
    /// `s` degree-2 rounds over the wires.
    pub inner: Vec<Vec<BinExt>>,
    /// `m~(rho_lane, rho_wire)`.
    pub value: BinExt,
}

impl SimdXorAndProof {
    /// `outer finals inner value` in the encoding of [`dsig_binfield::wire`].
    pub fn to_bytes(&self) -> Vec<u8> {
        put_proof(&self.outer, &self.finals, &self.inner, self.value)
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (outer, finals, inner, value) = get_proof(bytes)?;
        Some(Self { outer, finals, inner, value })
    }
}

/// `B` lanes' inputs (`lanes[l][x]` is input wire `x` of lane `l`, `B >= 64` a power of two)
/// packed wire-major: word `x * (B / 64) + l / 64`, bit `l % 64`.
pub fn pack_lanes(lanes: &[Vec<bool>]) -> Vec<u64> {
    let b = lanes.len();
    assert!(b.is_power_of_two() && b >= 64, "a power-of-two number of lanes, at least 64");
    let inputs = lanes[0].len();
    assert!(lanes.iter().all(|l| l.len() == inputs), "the same inputs in every lane");
    let per = b / 64;
    let mut out = vec![0u64; inputs * per];
    for (l, lane) in lanes.iter().enumerate() {
        for (x, &v) in lane.iter().enumerate() {
            out[x * per + l / 64] |= (v as u64) << (l % 64);
        }
    }
    out
}

/// Every wire of `2^lane_vars` lanes (`lane_vars >= 6`) from their packed inputs
/// ([`pack_lanes`]), 64 lanes per word operation. The result is the whole segment of a
/// [`SimdXorAndCo`] (`2^s` wires, zero past the circuit's wires).
pub fn eval_simd_witness_words(circuit: &Circuit, lane_vars: usize, input_words: &[u64]) -> Vec<u64> {
    assert!(lane_vars >= 6, "64 lanes per word");
    let per = 1usize << (lane_vars - 6);
    assert_eq!(input_words.len(), circuit.inputs() * per, "one word per input wire and 64 lanes");
    let mut w = vec![0u64; (1usize << circuit.segment_vars()) * per];
    w[..input_words.len()].copy_from_slice(input_words);
    for r in circuit.rows() {
        let out = r.out as usize * per;
        for j in 0..per {
            let form = |l: &Lin| l.ws.iter().fold(if l.c { u64::MAX } else { 0 }, |acc, &x| acc ^ w[x as usize * per + j]);
            let v = (form(&r.a) & form(&r.b)) ^ form(&r.c);
            w[out + j] = v;
        }
    }
    w
}

/// The segment for any `lane_vars` (each lane evaluated on its own below 64 lanes).
pub fn simd_witness(circuit: &Circuit, lane_vars: usize, lanes: &[Vec<bool>]) -> Vec<u64> {
    assert_eq!(lanes.len(), 1 << lane_vars);
    if lane_vars >= 6 {
        return eval_simd_witness_words(circuit, lane_vars, &pack_lanes(lanes));
    }
    let vars = lane_vars + circuit.segment_vars();
    let mut seg = vec![0u64; (1usize << vars).div_ceil(64)];
    for (l, lane) in lanes.iter().enumerate() {
        for (x, v) in circuit.eval(lane).into_iter().enumerate() {
            let p = (x << lane_vars) | l;
            seg[p / 64] |= (v as u64) << (p % 64);
        }
    }
    seg
}

/// `B = 2^lane_vars` lanes of `circuit` on segment `seg`, with every form of `asserts` zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdXorAndCo<'a> {
    pub circuit: &'a Circuit,
    pub seg: SegId,
    pub lane_vars: usize,
    pub asserts: Vec<Lin>,
}

impl<'a> SimdXorAndCo<'a> {
    /// Variables of the segment: `lane_vars + circuit.segment_vars()`.
    pub fn segment_vars(circuit: &Circuit, lane_vars: usize) -> usize {
        lane_vars + circuit.segment_vars()
    }

    pub fn new(layout: &Layout, name: &str, circuit: &'a Circuit, lane_vars: usize, asserts: Vec<Lin>) -> Result<Self, XorAndError> {
        let seg = layout.id(name).ok_or(XorAndError::Segment)?;
        let co = Self { circuit, seg, lane_vars, asserts };
        co.check(layout)?;
        Ok(co)
    }

    /// [`Self::new`] asserting every output form of the circuit zero in every lane.
    pub fn with_outputs_asserted(layout: &Layout, name: &str, circuit: &'a Circuit, lane_vars: usize) -> Result<Self, XorAndError> {
        Self::new(layout, name, circuit, lane_vars, circuit.outputs().to_vec())
    }

    fn check(&self, layout: &Layout) -> Result<(), XorAndError> {
        let wires = self.circuit.wires();
        let ok = self.lane_vars <= 24
            && self.asserts.iter().all(|f| f.ws.iter().all(|&x| (x as usize) < wires))
            && layout.segments().len() > self.seg.0
            && layout.segment(self.seg).vars == Self::segment_vars(self.circuit, self.lane_vars);
        if ok { Ok(()) } else { Err(XorAndError::Segment) }
    }

    fn s(&self) -> usize {
        self.circuit.segment_vars()
    }

    /// Outer rows: the circuit's rows, then the assertions.
    fn outer_rows(&self) -> usize {
        self.circuit.rows().len() + self.asserts.len()
    }

    fn row_vars(&self) -> usize {
        self.outer_rows().max(1).next_power_of_two().trailing_zeros() as usize
    }

    /// Table position of wire `x` of lane `l`.
    pub fn position(&self, layout: &Layout, lane: usize, wire: usize) -> usize {
        assert!(lane < 1 << self.lane_vars && wire < self.circuit.wires());
        layout.position(self.seg, (wire << self.lane_vars) | lane)
    }

    /// Copy the segment `seg_words` ([`eval_simd_witness_words`], [`simd_witness`]) into the table.
    pub fn fill(&self, layout: &Layout, seg_words: &[u64], words: &mut [u64]) {
        words[layout.word_range(self.seg)].copy_from_slice(seg_words);
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, XorAndError> {
        self.check(layout)?;
        t.absorb_digest32(LABEL, self.circuit.digest());
        let mut bytes = Vec::with_capacity(24 + 8 * self.asserts.len());
        bytes.extend_from_slice(&(self.seg.0 as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.lane_vars as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.asserts.len() as u64).to_le_bytes());
        for f in &self.asserts {
            bytes.push(f.c as u8);
            bytes.extend_from_slice(&(f.ws.len() as u32).to_le_bytes());
            f.ws.iter().for_each(|w| bytes.extend_from_slice(&w.to_le_bytes()));
        }
        // The assertion forms are a byte, a 32-bit count and 32-bit wire indices: a byte string.
        t.absorb_header(LABEL, &bytes);
        Ok(t.challenge_exts(self.lane_vars + self.row_vars()))
    }

    /// Visit outer row `k`'s forms `(A, B, C, out)`: an assertion is `(0, 0, F, none)`.
    fn for_each_row(&self, mut f: impl FnMut(usize, &Lin, &Lin, &Lin, Option<u32>)) {
        let zero = Lin::zero();
        for (k, r) in self.circuit.rows().iter().enumerate() {
            f(k, &r.a, &r.b, &r.c, Some(r.out));
        }
        let base = self.circuit.rows().len();
        for (j, a) in self.asserts.iter().enumerate() {
            f(base + j, &zero, &zero, a, None);
        }
    }

    /// `K = sum_k eq(rho_row, k) (a0_k + gamma b0_k + gamma^2 c0_k)`.
    fn constants(&self, e: &[BinExt], gamma: BinExt) -> BinExt {
        let g2 = gamma * gamma;
        let mut k = BinExt::ZERO;
        let pick = |on: bool, x: BinExt| if on { x } else { BinExt::ZERO };
        self.for_each_row(|i, a, b, c, _| k ^= e[i] * (pick(a.c, BinExt::ONE) ^ pick(b.c, gamma) ^ pick(c.c, g2)));
        k
    }

    /// `W` on the `2^s` wires (prover).
    fn weights(&self, e: &[BinExt], gamma: BinExt) -> Vec<BinExt> {
        let n = 1usize << self.s();
        let (mut wa, mut wb, mut wc) = (vec![BinExt::ZERO; n], vec![BinExt::ZERO; n], vec![BinExt::ZERO; n]);
        self.for_each_row(|k, a, b, c, out| {
            let ek = e[k];
            a.ws.iter().for_each(|&i| wa[i as usize] ^= ek);
            b.ws.iter().for_each(|&i| wb[i as usize] ^= ek);
            c.ws.iter().for_each(|&i| wc[i as usize] ^= ek);
            if let Some(o) = out {
                wc[o as usize] ^= ek;
            }
        });
        let g2 = gamma * gamma;
        (0..n).map(|x| wa[x] ^ (gamma * wb[x]) ^ (g2 * wc[x])).collect()
    }

    /// `W~(rho_wire)` from `e = eq(rho_row, .)` and `f = eq(rho_wire, .)` (verifier): one table
    /// lookup per wire occurrence, three multiplications per row.
    fn weight_eval(&self, e: &[BinExt], f: &[BinExt], gamma: BinExt) -> BinExt {
        let sum = |l: &Lin| l.ws.iter().fold(BinExt::ZERO, |acc, &i| acc ^ f[i as usize]);
        let (mut sa, mut sb, mut sc) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        self.for_each_row(|k, a, b, c, out| {
            let ek = e[k];
            sa ^= ek * sum(a);
            sb ^= ek * sum(b);
            sc ^= ek * (sum(c) ^ out.map_or(BinExt::ZERO, |o| f[o as usize]));
        });
        sa ^ (gamma * (sb ^ (gamma * sc)))
    }

    /// Lanes of wire `x` as words, lane `l` at bit `l % 64` of word `l / 64`.
    fn wire_lanes(&self, seg: &[u64], x: usize, out: &mut [u64]) {
        let b = self.lane_vars;
        if b >= 6 {
            let per = 1usize << (b - 6);
            out.copy_from_slice(&seg[x * per..(x + 1) * per]);
        } else {
            let p = x << b;
            out[0] = (seg[p / 64] >> (p % 64)) & ((1u64 << (1 << b)) - 1);
        }
    }
}

impl CoProver for SimdXorAndCo<'_> {
    type Proof = SimdXorAndProof;
    type Error = XorAndError;

    /// Proves the rows for the wires the table holds; on wires that violate a row or an
    /// assertion in any lane the result is a proof the verifier rejects.
    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(SimdXorAndProof, Vec<Claim>), XorAndError> {
        let tau = self.bind(table.layout, t)?;
        let seg = table.segment(self.seg);
        let (b, r, s) = (self.lane_vars, self.row_vars(), self.s());
        let lanes = 1usize << b;
        let per = lanes.div_ceil(64);
        let all = if b >= 6 { u64::MAX } else { (1u64 << lanes) - 1 };

        // Evaluate every row's lanes bit-packed (`1` bit per (lane, row) instead of 40 bytes!),
        // then run bit-packed Round 0 directly on the `u64` words with half-size `eq_hi`.
        let total_rows = 1usize << r;
        let row_words = per;
        let (mut va_all, mut vb_all, mut vc_all) = (
            vec![0u64; total_rows * row_words],
            vec![0u64; total_rows * row_words],
            vec![0u64; total_rows * row_words],
        );
        let mut scratch = vec![0u64; per];
        let mut form = |l: &Lin, acc: &mut [u64]| {
            acc.fill(if l.c { all } else { 0 });
            for &x in &l.ws {
                self.wire_lanes(seg, x as usize, &mut scratch);
                acc.iter_mut().zip(&scratch).for_each(|(a, &w)| *a ^= w);
            }
        };
        let mut vo = vec![0u64; per];
        self.for_each_row(|k, a, bf, c, out| {
            let off = k * row_words;
            form(a, &mut va_all[off..off + row_words]);
            form(bf, &mut vb_all[off..off + row_words]);
            form(c, &mut vc_all[off..off + row_words]);
            if let Some(o) = out {
                form(&Lin::wire(o), &mut vo);
                vc_all[off..off + row_words].iter_mut().zip(&vo).for_each(|(x, &y)| *x ^= y);
            }
        });

        let outer_vars = b + r;
        let mut outer = Vec::with_capacity(outer_vars);
        let mut rho = Vec::with_capacity(outer_vars);
        let finals = if outer_vars == 0 {
            [
                BinExt::from_bit(va_all[0] & 1 == 1),
                BinExt::from_bit(vb_all[0] & 1 == 1),
                BinExt::from_bit(vc_all[0] & 1 == 1),
            ]
        } else {
            // Bit lookup helper for flattened index `idx = (row << b) | lane`.
            let get_bit = |arr: &[u64], idx: usize| -> u64 {
                let row = idx >> b;
                let lane = idx & (lanes - 1);
                (arr[row * row_words + (lane >> 6)] >> (lane & 63)) & 1
            };
            let t0 = BinExt::ONE ^ tau[0];
            let eq_hi = eq_table(&tau[1..]);
            let pairs = eq_hi.len();
            let (u0, u1, u2) = if b >= 6 {
                // Fast word-parallel path (`lanes >= 64`, `row_words = lanes / 64`, pairs align inside `u64` words).
                let total_words = total_rows * row_words;
                dsig_field::par::fold_range(
                    total_words,
                    1 << 8,
                    || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                    |(mut x0, mut x1, mut x2), w_idx| {
                        let (wa, wb, wc) = (va_all[w_idx], vb_all[w_idx], vc_all[w_idx]);
                        let (a0, a1) = (wa & 0x5555_5555_5555_5555, (wa >> 1) & 0x5555_5555_5555_5555);
                        let (b0, b1) = (wb & 0x5555_5555_5555_5555, (wb >> 1) & 0x5555_5555_5555_5555);
                        let (c0, c1) = (wc & 0x5555_5555_5555_5555, (wc >> 1) & 0x5555_5555_5555_5555);
                        let da = a0 ^ a1;
                        let db = b0 ^ b1;
                        let mut p0 = (a0 & b0) ^ c0;
                        let mut p1 = (a0 & db) ^ (da & b0) ^ (c0 ^ c1);
                        let mut p2 = da & db;
                        let base = w_idx * 32;
                        while p0 != 0 {
                            let bit = p0.trailing_zeros() as usize;
                            x0 ^= eq_hi[base + (bit >> 1)];
                            p0 &= p0 - 1;
                        }
                        while p1 != 0 {
                            let bit = p1.trailing_zeros() as usize;
                            x1 ^= eq_hi[base + (bit >> 1)];
                            p1 &= p1 - 1;
                        }
                        while p2 != 0 {
                            let bit = p2.trailing_zeros() as usize;
                            x2 ^= eq_hi[base + (bit >> 1)];
                            p2 &= p2 - 1;
                        }
                        (x0, x1, x2)
                    },
                    |(a0, a1, a2), (b0, b1, b2)| (a0 ^ b0, a1 ^ b1, a2 ^ b2),
                )
            } else {
                dsig_field::par::fold_range(
                    pairs,
                    1 << 11,
                    || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                    |(mut x0, mut x1, mut x2), j| {
                        let (a0, a1) = (get_bit(&va_all, 2 * j), get_bit(&va_all, 2 * j + 1));
                        let (b0, b1) = (get_bit(&vb_all, 2 * j), get_bit(&vb_all, 2 * j + 1));
                        let (c0, c1) = (get_bit(&vc_all, 2 * j), get_bit(&vc_all, 2 * j + 1));
                        let da = a0 ^ a1;
                        let db = b0 ^ b1;
                        let eh = eq_hi[j];
                        if ((a0 & b0) ^ c0) != 0 {
                            x0 ^= eh;
                        }
                        if ((a0 & db) ^ (da & b0) ^ (c0 ^ c1)) != 0 {
                            x1 ^= eh;
                        }
                        if (da & db) != 0 {
                            x2 ^= eh;
                        }
                        (x0, x1, x2)
                    },
                    |(a0, a1, a2), (b0, b1, b2)| (a0 ^ b0, a1 ^ b1, a2 ^ b2),
                )
            };
            let msg0 = crate::eval_deg3_nodes(t0 * u0, (t0 * u1) ^ u0, (t0 * u2) ^ u1, u2);
            t.absorb_ext(LABEL_OUTER, &msg0);
            let r0 = t.challenge_ext();
            outer.push(msg0);
            rho.push(r0);

            let scale0 = t0 ^ r0;
            let mut te = vec![BinExt::ZERO; pairs];
            dsig_field::par::for_each_chunk_mut(&mut te, 1 << 12, |off, chunk| {
                dsig_binfield::ext::scale_slice(scale0, &eq_hi[off..off + chunk.len()], chunk);
            });
            let folded = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
            let fold_packed = |arr: &[u64]| -> Vec<BinExt> {
                if b >= 6 {
                    let mut out = vec![BinExt::ZERO; pairs];
                    dsig_field::par::for_each_aligned_chunk_mut(&mut out, 32, 1 << 7, |off, chunk| {
                        for (ci, sub) in chunk.as_chunks_mut::<32>().0.iter_mut().enumerate() {
                            let mut w = arr[(off >> 5) + ci];
                            for slot in sub.iter_mut() {
                                *slot = folded[(w & 3) as usize];
                                w >>= 2;
                            }
                        }
                    });
                    out
                } else {
                    dsig_field::par::map_range(pairs, 1 << 11, |j| {
                        folded[(get_bit(arr, 2 * j) | (get_bit(arr, 2 * j + 1) << 1)) as usize]
                    })
                }
            };
            let (mut ta, mut tb, mut tc) = (fold_packed(&va_all), fold_packed(&vb_all), fold_packed(&vc_all));
            drop(va_all);
            drop(vb_all);
            drop(vc_all);

            for _ in 1..outer_vars {
                let msg = crate::outer_deg3_round(&te, &ta, &tb, &tc).to_vec();
                t.absorb_ext(LABEL_OUTER, &msg);
                let rk = t.challenge_ext();
                outer.push(msg);
                rho.push(rk);
                te = dsig_binfield::poly::fold(&te, rk);
                ta = dsig_binfield::poly::fold(&ta, rk);
                tb = dsig_binfield::poly::fold(&tb, rk);
                tc = dsig_binfield::poly::fold(&tc, rk);
            }
            [ta[0], tb[0], tc[0]]
        };
        t.absorb_ext(LABEL_FINALS, &finals);
        let gamma = t.challenge_ext();
        let (rho_lane, rho_row) = rho.split_at(b);

        // The rank-1 collapse: fold the lanes away at `rho_lane` in parallel.
        let el = eq_table(rho_lane);
        let m: Vec<BinExt> = dsig_field::par::map_range(1usize << s, 1 << 8, |x| {
            let mut words = vec![0u64; per];
            self.wire_lanes(seg, x, &mut words);
            let mut acc = BinExt::ZERO;
            for (wi, &wd) in words.iter().enumerate() {
                let mut wd = wd;
                while wd != 0 {
                    acc ^= el[64 * wi + wd.trailing_zeros() as usize];
                    wd &= wd - 1;
                }
            }
            acc
        });
        let e_row = eq_table(rho_row);
        let w = self.weights(&e_row, gamma);
        let target = finals[0] ^ (gamma * (finals[1] ^ (gamma * finals[2]))) ^ self.constants(&e_row, gamma);
        let mut inner = Vec::with_capacity(s);
        let mut rho_wire = Vec::with_capacity(s);
        let value = crate::prove_inner_dense_tail(w, m, target, s, LABEL_INNER, t, &mut inner, &mut rho_wire);
        t.absorb_ext(LABEL_VALUE, &[value]);
        let point: Vec<BinExt> = rho_lane.iter().chain(&rho_wire).copied().collect();
        Ok((SimdXorAndProof { outer, finals, inner, value }, vec![(table.layout.lift(self.seg, &point), value)]))
    }
}

impl CoVerifier for SimdXorAndCo<'_> {
    type Proof = SimdXorAndProof;
    type Error = XorAndError;

    fn verify(&self, layout: &Layout, proof: &SimdXorAndProof, t: &mut BinTranscript) -> Result<Vec<Claim>, XorAndError> {
        let tau = self.bind(layout, t)?;
        let (b, r, s) = (self.lane_vars, self.row_vars(), self.s());
        let (rho, reduced) = verify_rounds(t, LABEL_OUTER, BinExt::ZERO, &proof.outer, b + r, 3).ok_or(XorAndError::ProofShape)?;
        let [va, vb, vc] = proof.finals;
        if reduced != eq_eval(&tau, &rho) * ((va * vb) ^ vc) {
            return Err(XorAndError::Outer);
        }
        t.absorb_ext(LABEL_FINALS, &proof.finals);
        let gamma = t.challenge_ext();
        let (rho_lane, rho_row) = rho.split_at(b);
        let e = eq_table(rho_row);
        let target = va ^ (gamma * (vb ^ (gamma * vc))) ^ self.constants(&e, gamma);
        let (rho_wire, reduced) = verify_rounds(t, LABEL_INNER, target, &proof.inner, s, 2).ok_or(XorAndError::ProofShape)?;
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        if reduced != self.weight_eval(&e, &eq_table(&rho_wire), gamma) * proof.value {
            return Err(XorAndError::Inner);
        }
        let point: Vec<BinExt> = rho_lane.iter().chain(&rho_wire).copied().collect();
        Ok(vec![(layout.lift(self.seg, &point), proof.value)])
    }
}

/// A toy rollup step: an angelic Merkle update of a 32-bit-word tree under a toy ARX
/// compression. Not a hash anyone should rely on: it exercises muxes, adders, rotations and
/// assertions at test scale.
#[cfg(test)]
pub(crate) mod rollup {
    use crate::{CircuitBuilder, Lin, const_word32, rotl_word32, xor_word32};

    pub const DEPTH: usize = 4;
    pub const PRE_ROOT: usize = 0;
    pub const LEAF: usize = 32;
    pub const DELTA: usize = 64;
    pub const SIBLINGS: usize = 96;
    pub const DIRS: usize = SIBLINGS + 32 * DEPTH;
    pub const INPUTS: usize = DIRS + DEPTH;

    pub fn mix(l: u32, r: u32) -> u32 {
        let x = l.wrapping_add(r);
        let y = x.rotate_left(7) ^ r ^ 0x9E37_79B9;
        let z = y.wrapping_add(l.rotate_left(13));
        z.rotate_left(5) ^ x
    }

    pub fn mix_circuit(bd: &mut CircuitBuilder, l: &[Lin; 32], r: &[Lin; 32]) -> [Lin; 32] {
        let x = bd.add32(l, r);
        let y = xor_word32(&xor_word32(&rotl_word32(&x, 7), r), &const_word32(0x9E37_79B9));
        let z = bd.add32(&y, &rotl_word32(l, 13));
        let o = xor_word32(&rotl_word32(&z, 5), &x);
        let mut out = Vec::with_capacity(32);
        for f in o {
            out.push(bd.pin_form(f));
        }
        out.try_into().expect("32 bits")
    }

    /// The root over `leaf` along the path `(siblings, dirs)`; `dir = 1` puts the current node right.
    pub fn path_circuit(bd: &mut CircuitBuilder, leaf: [Lin; 32], sibs: &[[Lin; 32]], dirs: &[Lin]) -> [Lin; 32] {
        let mut cur = leaf;
        for (sib, d) in sibs.iter().zip(dirs) {
            let mut left = Vec::with_capacity(32);
            for j in 0..32 {
                left.push(bd.emit(d.clone(), cur[j].xor(&sib[j]), cur[j].clone()));
            }
            let left: [Lin; 32] = left.try_into().expect("32 bits");
            let right: [Lin; 32] = core::array::from_fn(|j| left[j].xor(&cur[j]).xor(&sib[j]));
            cur = mix_circuit(bd, &left, &right);
        }
        cur
    }

    /// Outputs: the new root. Assertions: the old root equals `pre_root`.
    pub fn step_circuit() -> (crate::Circuit, Vec<Lin>) {
        let mut bd = CircuitBuilder::new(INPUTS);
        let word = |bd: &CircuitBuilder, at: usize| -> [Lin; 32] { bd.input_bits(at, 32).try_into().expect("32") };
        let pre = word(&bd, PRE_ROOT);
        let leaf = word(&bd, LEAF);
        let delta = word(&bd, DELTA);
        let sibs: Vec<[Lin; 32]> = (0..DEPTH).map(|lv| word(&bd, SIBLINGS + 32 * lv)).collect();
        let dirs = bd.input_bits(DIRS, DEPTH);
        let old = path_circuit(&mut bd, leaf.clone(), &sibs, &dirs);
        let new_leaf = bd.add32(&leaf, &delta);
        let new = path_circuit(&mut bd, new_leaf, &sibs, &dirs);
        let asserts = (0..32).map(|j| old[j].xor(&pre[j])).collect();
        (bd.finish(new.to_vec()), asserts)
    }

    /// A tree of `2^DEPTH` leaves.
    #[derive(Clone)]
    pub struct Tree(pub Vec<u32>);

    impl Tree {
        fn levels(&self) -> Vec<Vec<u32>> {
            let mut lv = vec![self.0.clone()];
            while lv.last().unwrap().len() > 1 {
                let up = lv.last().unwrap().chunks(2).map(|p| mix(p[0], p[1])).collect();
                lv.push(up);
            }
            lv
        }

        pub fn root(&self) -> u32 {
            self.levels().last().unwrap()[0]
        }

        /// The inputs of a step that adds `delta` to leaf `idx`, and the tree after it.
        pub fn step(&self, idx: usize, delta: u32) -> (Vec<bool>, Tree) {
            let levels = self.levels();
            let mut w = vec![false; INPUTS];
            let mut put = |at: usize, v: u32| (0..32).for_each(|j| w[at + j] = (v >> j) & 1 == 1);
            put(PRE_ROOT, self.root());
            put(LEAF, self.0[idx]);
            put(DELTA, delta);
            for (lv, level) in levels.iter().take(DEPTH).enumerate() {
                put(SIBLINGS + 32 * lv, level[(idx >> lv) ^ 1]);
            }
            for lv in 0..DEPTH {
                w[DIRS + lv] = (idx >> lv) & 1 == 1;
            }
            let mut next = self.clone();
            next.0[idx] = next.0[idx].wrapping_add(delta);
            (w, next)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::rollup::*;
    use super::*;
    use dsig_binfield::BinTarget;
    use dsig_slab::keccak::{KeccakCo, KeccakSponge1BlockCo, SpongeProof, Variant};
    use dsig_slab::self_shout::{SelfShoutCo, SelfShoutProof, ShoutDigitBase};
    use dsig_slab::wiring::{Wiring, WiringPart, WiringProof};
    use dsig_slab::{SlabError, SlabOpening, SlabProver, SlabVerifier};
    use std::time::{Duration, Instant};

    /// Honest lanes of the step circuit: a chain of `B` updates of one tree.
    fn chain(lanes: usize, deltas: impl Fn(usize) -> u32) -> (Vec<Vec<bool>>, Vec<u32>) {
        let mut tree = Tree((0..1u32 << DEPTH).map(|i| i.wrapping_mul(0x0101_0101) ^ 0x5A5A_0000).collect());
        let mut inputs = Vec::with_capacity(lanes);
        let mut roots = vec![tree.root()];
        for l in 0..lanes {
            let (w, next) = tree.step((5 * l + 3) % (1 << DEPTH), deltas(l));
            inputs.push(w);
            tree = next;
            roots.push(tree.root());
        }
        (inputs, roots)
    }

    fn prove_verify(co: &SimdXorAndCo<'_>, layout: &Layout, words: &[u64]) -> (Result<(), XorAndError>, SimdXorAndProof, Duration) {
        let mut rng = XofRng::from_seed([1; 32]);
        let mut tp = BinTranscript::new(b"simd");
        let (proof, claims) = co.prove(&Bits { layout, words }, &mut rng, &mut tp).unwrap();
        let bytes = proof.to_bytes();
        let decoded = SimdXorAndProof::from_bytes(&bytes).unwrap();
        assert_eq!(decoded, proof);
        assert!(SimdXorAndProof::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        assert!(SimdXorAndProof::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none());
        let mut best = Duration::MAX;
        let mut outcome = Ok(());
        for _ in 0..7 {
            let mut tv = BinTranscript::new(b"simd");
            let start = Instant::now();
            let got = co.verify(layout, &decoded, &mut tv);
            best = best.min(start.elapsed());
            outcome = got.map(|c| {
                assert_eq!(c, claims);
                // The claim is true of the table: the collapse lifted it to the right point.
                let (z, v) = &c[0];
                assert_eq!(dsig_binfield::poly::mle_eval_bits(words, z), *v);
            });
        }
        (outcome, proof, best)
    }

    fn setup(circuit: &Circuit, b: usize, lanes: &[Vec<bool>]) -> (Layout, Vec<u64>) {
        let layout = Layout::new(&[("steps", SimdXorAndCo::segment_vars(circuit, b))]).unwrap();
        let mut words = vec![0u64; layout.words()];
        words[layout.word_range(SegId(0))].copy_from_slice(&simd_witness(circuit, b, lanes));
        (layout, words)
    }

    #[test]
    fn packed_witness_matches_per_lane_evaluation() {
        let (c, _) = step_circuit();
        let (inputs, _) = chain(128, |l| 1000 + l as u32);
        let seg = eval_simd_witness_words(&c, 7, &pack_lanes(&inputs));
        for (l, inp) in inputs.iter().enumerate() {
            for (x, v) in c.eval(inp).into_iter().enumerate() {
                let p = (x << 7) | l;
                assert_eq!((seg[p / 64] >> (p % 64)) & 1 == 1, v, "lane {l} wire {x}");
            }
        }
    }

    #[test]
    fn lanes_verify_and_reject_mutations_b64_b256() {
        let (c, asserts) = step_circuit();
        for b in [6usize, 8] {
            let (inputs, roots) = chain(1 << b, |l| 77 * l as u32 + 1);
            let (layout, words) = setup(&c, b, &inputs);
            let co = SimdXorAndCo::new(&layout, "steps", &c, b, asserts.clone()).unwrap();
            // Every lane's output is the next root.
            for l in [0, (1 << b) - 1] {
                let out: u32 = (0..32).fold(0, |acc, j| {
                    let p = co.position(&layout, l, c.output_wire(j).unwrap());
                    acc | ((((words[p / 64] >> (p % 64)) & 1) as u32) << j)
                });
                assert_eq!(out, roots[l + 1]);
            }
            let (ok, proof, t) = prove_verify(&co, &layout, &words);
            assert_eq!(ok, Ok(()));
            eprintln!(
                "simd B={} rows={} wires={}: proof {} B, verify {:?}",
                1 << b,
                c.rows().len() + asserts.len(),
                c.wires(),
                proof.to_bytes().len(),
                t
            );

            // One computed wire of one lane flipped.
            let mut bad = words.clone();
            let p = co.position(&layout, 37, c.inputs() + 500);
            bad[p / 64] ^= 1 << (p % 64);
            assert_eq!(prove_verify(&co, &layout, &bad).0, Err(XorAndError::Outer));

            // A lane whose rows all hold but whose old root is not its `pre_root`.
            let mut lie = inputs.clone();
            lie[(1 << b) - 3][PRE_ROOT + 4] ^= true;
            let (_, bad) = setup(&c, b, &lie);
            assert_eq!(prove_verify(&co, &layout, &bad).0, Err(XorAndError::Outer));
            let unasserted = SimdXorAndCo::new(&layout, "steps", &c, b, Vec::new()).unwrap();
            assert_eq!(prove_verify(&unasserted, &layout, &bad).0, Ok(()), "without the assertion the rows hold");
        }
    }

    /// The verifier's work does not grow with the lanes: 64 and 4096 lanes of the same circuit.
    #[test]
    fn verifier_time_is_independent_of_lanes() {
        let mut bd = crate::CircuitBuilder::new(64);
        let l: [Lin; 32] = bd.input_bits(0, 32).try_into().unwrap();
        let r: [Lin; 32] = bd.input_bits(32, 32).try_into().unwrap();
        let o = mix_circuit(&mut bd, &l, &r);
        let c = bd.finish(o.to_vec());
        let mut times = Vec::new();
        for b in [6usize, 8, 12] {
            let lanes: Vec<Vec<bool>> =
                (0..1usize << b).map(|i| (0..64).map(|j| ((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (j % 64)) & 1 == 1).collect()).collect();
            let (layout, words) = setup(&c, b, &lanes);
            let co = SimdXorAndCo::new(&layout, "steps", &c, b, Vec::new()).unwrap();
            let (ok, proof, t) = prove_verify(&co, &layout, &words);
            assert_eq!(ok, Ok(()));
            assert_eq!(proof.outer.len(), b + c.row_vars());
            assert_eq!(proof.inner.len(), c.segment_vars(), "inner rounds do not depend on the lanes");
            eprintln!("simd timing B={:>5}: verify {:?} ({} outer + {} inner rounds)", 1 << b, t, proof.outer.len(), proof.inner.len());
            times.push(t);
        }
        // 64x the lanes, 6 more outer rounds: well under 2x (a lane-linear verifier would be 64x).
        assert!(times[2] < 2 * times[0] + Duration::from_micros(200), "{times:?}");
    }

    #[test]
    fn xorand_proof_codec_round_trips() {
        let (c, _) = step_circuit();
        let (inputs, _) = chain(1, |_| 5);
        let layout = Layout::new(&[("w", c.segment_vars())]).unwrap();
        let co = crate::XorAndCo::new(&layout, "w", &c).unwrap();
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &c.eval(&inputs[0]), &mut words);
        let mut tp = BinTranscript::new(b"x");
        let (proof, _) = co.prove(&Bits { layout: &layout, words: &words }, &mut XofRng::from_seed([0; 32]), &mut tp).unwrap();
        let bytes = proof.to_bytes();
        let hdr = 2 * dsig_binfield::wire::COUNT_BYTES;
        assert_eq!(bytes.len(), hdr + 40 * 3 * c.row_vars() + 3 * 40 + hdr + 40 * 2 * c.segment_vars() + 40);
        assert_eq!(XorAndProof::from_bytes(&bytes), Some(proof));
        assert_eq!(XorAndProof::from_bytes(&bytes[1..]), None);
    }

    // --------------------------------------------------------------------------------------------
    // The rollup batch: 64 lanes, a write-once arena, a sponge, the wiring, one opening.
    // --------------------------------------------------------------------------------------------

    const LANES_LOG: usize = 6;
    const ARENA_LOG: usize = 8;
    /// Keccak-256 of `post_root(last lane) || pre_root(lane 0)` for the arena of seed `0x4D`
    /// (also recomputed natively by [`dsig_field::keccak::keccak256`] in [`batch`]).
    const GOLDEN_DIGEST: &str = "23a5de93ee30571c480f2e89ffcb10cc757e4bd19c6bbd091df886b0dfcf31db";
    const GOLDEN_ROOTS: (u32, u32) = (0x4814_cc26, 0xbfa7_41fc);

    struct Batch {
        layout: Layout,
        words: Vec<u64>,
        circuit: Circuit,
        asserts: Vec<Lin>,
        wiring: Wiring,
        digest: [u8; 32],
        roots: Vec<u32>,
    }

    fn batch() -> Batch {
        let (circuit, asserts) = step_circuit();
        let lanes = 1usize << LANES_LOG;
        let mut rng = XofRng::from_seed([0x4D; 32]);
        let arena: Vec<u64> = (0..1usize << ARENA_LOG).map(|_| rng.next_u64()).collect();
        let addr = |l: usize| (37 * l + 11) % (1 << ARENA_LOG);
        let (inputs, roots) = chain(lanes, |l| arena[addr(l)] as u32);

        let shout_vars = SelfShoutCo::query_vars(ARENA_LOG, LANES_LOG, 6, ShoutDigitBase::Base4);
        let layout = Layout::new(&[
            ("steps", SimdXorAndCo::segment_vars(&circuit, LANES_LOG)),
            ("arena", SelfShoutCo::arena_vars(ARENA_LOG, 6)),
            ("reads", shout_vars),
            ("sponge", KeccakCo::vars(1)),
        ])
        .unwrap();
        let simd = SimdXorAndCo::new(&layout, "steps", &circuit, LANES_LOG, asserts.clone()).unwrap();
        let shout = SelfShoutCo::new(&layout, "arena", "reads", ARENA_LOG, LANES_LOG, 6, ShoutDigitBase::Base4).unwrap();
        let sponge = KeccakSponge1BlockCo::new(Variant::Keccak24, layout.id("sponge").unwrap(), 1, 8, 0x01).unwrap();

        let mut words = vec![0u64; layout.words()];
        simd.fill(&layout, &eval_simd_witness_words(&circuit, LANES_LOG, &pack_lanes(&inputs)), &mut words);
        shout.fill_arena(&layout, &arena, &mut words);
        shout.fill_queries(&layout, &(0..lanes).map(|l| (addr(l), arena[addr(l)])).collect::<Vec<_>>(), &mut words);
        let msg: Vec<u8> = roots[lanes].to_le_bytes().into_iter().chain(roots[0].to_le_bytes()).collect();
        sponge.fill(&layout, core::slice::from_ref(&msg), &mut words);
        let digest = dsig_field::keccak::keccak256(&msg);

        let mut wiring = Wiring::default();
        for l in 0..lanes {
            for j in 0..32 {
                let out = circuit.output_wire(j).unwrap();
                // Lane l's new root is lane l + 1's old root.
                if l + 1 < lanes {
                    wiring.equal(simd.position(&layout, l, out), simd.position(&layout, l + 1, PRE_ROOT + j));
                }
                // Lane l's delta is the low word of its arena read.
                wiring.equal(simd.position(&layout, l, DELTA + j), shout.val_bit_position(&layout, l, j));
            }
        }
        for j in 0..32 {
            let out = circuit.output_wire(j).unwrap();
            wiring.equal(sponge.bit_position(&layout, 0, j, false), simd.position(&layout, lanes - 1, out));
            wiring.equal(sponge.bit_position(&layout, 0, 32 + j, false), simd.position(&layout, 0, PRE_ROOT + j));
        }
        // The public statement: the sponge's digest.
        for b in 0..256 {
            wiring.fix(sponge.bit_position(&layout, 0, b, true), (digest[b / 8] >> (b % 8)) & 1 == 1);
        }
        assert!(wiring.holds(&Bits { layout: &layout, words: &words }));
        Batch { layout, words, circuit, asserts, wiring, digest, roots }
    }

    struct Proved {
        simd: Vec<u8>,
        shout: Vec<u8>,
        sponge: Vec<u8>,
        wiring: Vec<u8>,
        opening: Vec<u8>,
    }

    fn prove_batch(bt: &Batch, target: BinTarget) -> Proved {
        let simd = SimdXorAndCo::new(&bt.layout, "steps", &bt.circuit, LANES_LOG, bt.asserts.clone()).unwrap();
        let shout = SelfShoutCo::new(&bt.layout, "arena", "reads", ARENA_LOG, LANES_LOG, 6, ShoutDigitBase::Base4).unwrap();
        let sponge = KeccakSponge1BlockCo::new(Variant::Keccak24, bt.layout.id("sponge").unwrap(), 1, 8, 0x01).unwrap();
        let mut rng = XofRng::from_seed([2; 32]);
        let mut t = BinTranscript::new(b"rollup-batch");
        let mut sp = SlabProver::commit(bt.layout.clone(), bt.words.clone(), target, &bt.digest, &mut t).unwrap();
        let p1 = sp.run(&simd, &mut rng, &mut t).unwrap();
        let p2 = sp.run(&shout, &mut rng, &mut t).unwrap();
        let p3 = sp.run(&sponge, &mut rng, &mut t).unwrap();
        let p4 = sp.run(&bt.wiring, &mut rng, &mut t).unwrap();
        let opening = sp.open(&mut t).unwrap();
        Proved { simd: p1.to_bytes(), shout: p2.to_bytes(), sponge: p3.to_bytes(), wiring: p4.to_bytes(), opening: opening.to_bytes() }
    }

    #[derive(Debug, PartialEq)]
    enum Reject {
        Decode,
        Simd(SlabError<XorAndError>),
        Shout(SlabError<dsig_slab::SelfShoutError>),
        Sponge(SlabError<dsig_slab::SpongeError>),
        Wiring(SlabError<dsig_slab::WiringError>),
        Opening(dsig_slab::OpeningError),
    }

    /// The verifier, from bytes alone; the time of decoding and of each component.
    fn verify_batch(bt: &Batch, digest: &[u8; 32], wiring: &Wiring, p: &Proved, target: BinTarget) -> Result<[Duration; 6], Reject> {
        let mut clock = Instant::now();
        let mut times = [Duration::ZERO; 6];
        let mut lap = |i: usize| {
            times[i] = clock.elapsed();
            clock = Instant::now();
        };
        let simd = SimdXorAndCo::new(&bt.layout, "steps", &bt.circuit, LANES_LOG, bt.asserts.clone()).unwrap();
        let shout = SelfShoutCo::new(&bt.layout, "arena", "reads", ARENA_LOG, LANES_LOG, 6, ShoutDigitBase::Base4).unwrap();
        let sponge = KeccakSponge1BlockCo::new(Variant::Keccak24, bt.layout.id("sponge").unwrap(), 1, 8, 0x01).unwrap();
        let opening = SlabOpening::from_bytes(&p.opening).ok_or(Reject::Decode)?;
        let p1 = SimdXorAndProof::from_bytes(&p.simd).ok_or(Reject::Decode)?;
        let p2 = SelfShoutProof::from_bytes(&p.shout).ok_or(Reject::Decode)?;
        let p3 = SpongeProof::from_bytes(&p.sponge).ok_or(Reject::Decode)?;
        let p4 = WiringProof::from_bytes(&p.wiring).ok_or(Reject::Decode)?;
        let mut t = BinTranscript::new(b"rollup-batch");
        let mut sv = SlabVerifier::new(bt.layout.clone(), &opening.commitment, target, digest, &mut t).unwrap();
        lap(0);
        sv.run(&simd, &p1, &mut t).map_err(Reject::Simd)?;
        lap(1);
        sv.run(&shout, &p2, &mut t).map_err(Reject::Shout)?;
        lap(2);
        sv.run(&sponge, &p3, &mut t).map_err(Reject::Sponge)?;
        lap(3);
        sv.run(wiring, &p4, &mut t).map_err(Reject::Wiring)?;
        lap(4);
        sv.finish(&opening, &mut t).map_err(Reject::Opening)?;
        lap(5);
        Ok(times)
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn rollup_batch_end_to_end() {
        let bt = batch();
        eprintln!("rollup: digest {} roots {:#010x} -> {:#010x}", hex(&bt.digest), bt.roots[0], bt.roots[1 << LANES_LOG]);
        assert_eq!(hex(&bt.digest), GOLDEN_DIGEST);
        assert_eq!((bt.roots[0], bt.roots[1 << LANES_LOG]), GOLDEN_ROOTS);
        let n = bt.layout.bit_vars();
        for target in [BinTarget::Qrom128, BinTarget::Classical128] {
            let p = prove_batch(&bt, target);
            // Proof shapes are functions of the statement alone.
            let s = bt.circuit.segment_vars();
            let r = (bt.circuit.rows().len() + bt.asserts.len()).next_power_of_two().trailing_zeros() as usize;
            let hdr = 2 * dsig_binfield::wire::COUNT_BYTES;
            assert_eq!(p.simd.len(), hdr + 40 * 3 * (LANES_LOG + r) + 120 + hdr + 40 * 2 * s + 40);
            let wp = WiringProof::from_bytes(&p.wiring).expect("wiring proof decodes");
            assert_eq!(p.wiring.len(), wp.wire_len());
            // Per-component minimum over runs.
            let mut best = [Duration::MAX; 6];
            for _ in 0..9 {
                let times = verify_batch(&bt, &bt.digest, &bt.wiring, &p, target).unwrap();
                best.iter_mut().zip(times).for_each(|(b, t)| *b = (*b).min(t));
            }
            let total = p.simd.len() + p.shout.len() + p.sponge.len() + p.wiring.len() + p.opening.len();
            eprintln!(
                "rollup {target:?}: table 2^{n} bits | simd {} B, self-shout {} B, sponge {} B, wiring {} B, opening {} B | total {} B | verify: decode {:?} simd {:?} self-shout {:?} sponge {:?} wiring {:?} opening {:?} = {:?}",
                p.simd.len(),
                p.shout.len(),
                p.sponge.len(),
                p.wiring.len(),
                p.opening.len(),
                total,
                best[0],
                best[1],
                best[2],
                best[3],
                best[4],
                best[5],
                best.iter().sum::<Duration>()
            );
        }
    }

    /// Each component catches its own lie in the assembled batch.
    #[test]
    fn rollup_batch_rejects_each_lie() {
        let bt = batch();
        let target = BinTarget::Classical128;
        let honest = prove_batch(&bt, target);

        // A different public digest: the statement differs, so the wiring's fixed bits do too.
        let mut other = bt.digest;
        other[0] ^= 1;
        let mut wiring = bt.wiring.clone();
        wiring.fixed[0].1 ^= true;
        assert!(verify_batch(&bt, &other, &wiring, &honest, target).is_err());

        // Bit-level tampering with each component's proof bytes.
        for which in 0..5 {
            let mut p = Proved { simd: honest.simd.clone(), shout: honest.shout.clone(), sponge: honest.sponge.clone(), wiring: honest.wiring.clone(), opening: honest.opening.clone() };
            let buf = match which {
                0 => &mut p.simd,
                1 => &mut p.shout,
                2 => &mut p.sponge,
                3 => &mut p.wiring,
                _ => &mut p.opening,
            };
            let at = buf.len() - 7;
            buf[at] ^= 0x10;
            assert!(verify_batch(&bt, &bt.digest, &bt.wiring, &p, target).is_err(), "component {which}");
        }

        // A witness lie in each component, honestly proved.
        type Lie = Box<dyn Fn(&Batch) -> Vec<u64>>;
        let lies: [(&str, Lie); 3] = [
            ("lane row", Box::new(|bt: &Batch| {
                let simd = SimdXorAndCo::new(&bt.layout, "steps", &bt.circuit, LANES_LOG, bt.asserts.clone()).unwrap();
                let mut w = bt.words.clone();
                let p = simd.position(&bt.layout, 20, bt.circuit.inputs() + 3);
                w[p / 64] ^= 1 << (p % 64);
                w
            })),
            ("arena read", Box::new(|bt: &Batch| {
                let shout = SelfShoutCo::new(&bt.layout, "arena", "reads", ARENA_LOG, LANES_LOG, 6, ShoutDigitBase::Base4).unwrap();
                let mut w = bt.words.clone();
                let p = shout.arena_bit_position(&bt.layout, (37 * 9 + 11) % 256, 3);
                w[p / 64] ^= 1 << (p % 64);
                w
            })),
            ("sponge capacity", Box::new(|bt: &Batch| {
                let sponge = KeccakSponge1BlockCo::new(Variant::Keccak24, bt.layout.id("sponge").unwrap(), 1, 8, 0x01).unwrap();
                let mut w = bt.words.clone();
                let p = sponge.bit_position(&bt.layout, 0, 1500, false);
                w[p / 64] ^= 1 << (p % 64);
                w
            })),
        ];
        for (name, lie) in &lies {
            let bad = Batch {
                layout: bt.layout.clone(),
                words: lie(&bt),
                circuit: bt.circuit.clone(),
                asserts: bt.asserts.clone(),
                wiring: bt.wiring.clone(),
                digest: bt.digest,
                roots: bt.roots.clone(),
            };
            let p = prove_batch(&bad, target);
            let got = verify_batch(&bad, &bad.digest, &bad.wiring, &p, target);
            eprintln!("rollup lie {name}: {got:?}");
            assert!(got.is_err(), "{name}");
        }
    }

    #[test]
    fn wiring_proof_codec_is_strict() {
        let bt = batch();
        let p = prove_batch(&bt, BinTarget::Classical128);
        let w = WiringProof::from_bytes(&p.wiring).unwrap();
        assert_eq!(w.to_bytes(), p.wiring);
        assert_eq!(w.wire_len(), p.wiring.len());
        assert!(WiringProof::from_bytes(&p.wiring[..p.wiring.len() - 1]).is_none());
        assert!(WiringProof::from_bytes(&[p.wiring.as_slice(), &[0]].concat()).is_none());
        let mut lie = p.wiring.clone();
        lie[0] ^= 1;
        assert!(WiringProof::from_bytes(&lie).is_none(), "part count disagrees with the length");
        // A golden vector of the layout: one block part with `sum = 0`, one round `c0 = 1`,
        // `c2 = basis(64)`, and `value = 0`: `u64 parts | u64 rounds | sum | c0 | c2 | value`.
        let golden = WiringProof {
            parts: vec![WiringPart { sum: BinExt::ZERO, rounds: vec![[BinExt::ONE, BinExt::basis(64)]], value: BinExt::ZERO }],
        };
        let mut want = vec![0u8; 8 + 8 + 4 * 40];
        want[0] = 1;
        want[8] = 1;
        want[16 + 40] = 1;
        want[16 + 80 + 8] = 1;
        assert_eq!(golden.to_bytes(), want);
        assert_eq!(WiringProof::from_bytes(&want), Some(golden));
    }
}

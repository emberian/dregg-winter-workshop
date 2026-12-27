//! `SLBC` lowering, closed-form block sums and end-to-end host-prover / `#![no_std]` crank tests.

extern crate std;

use super::*;
use crate::field::{Ext3, eq_at_index};

struct Xs(u64);

impl Xs {
    fn u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn ext(&mut self) -> Ext3 {
        Ext3([self.u64(), self.u64(), self.u64()])
    }
    fn exts<const N: usize>(&mut self) -> [Ext3; N] {
        core::array::from_fn(|_| self.ext())
    }
}

fn ws_put(ws: &mut [u8], off: usize, k: usize, v: Ext3) {
    ws[off + k * EXT3_BYTES..off + (k + 1) * EXT3_BYTES].copy_from_slice(&v.to_bytes());
}

#[test]
fn layout_is_aligned_largest_first() {
    let vars = [2u8, 5, 3, 5, 0];
    let mut bases = [0u32; 5];
    let span = slir_layout(&vars, &mut bases).unwrap();
    assert_eq!(span, 4 + 32 + 8 + 32 + 1);
    for (i, &v) in vars.iter().enumerate() {
        assert_eq!(bases[i] % (1 << v), 0, "region {i} aligned");
    }
    assert_eq!((bases[1], bases[3]), (0, 32));
}

#[test]
fn eq_prefix_sum_matches_brute_force() {
    let mut x = Xs(7);
    let a: [Ext3; 5] = x.exts();
    for limit in 0..=33 {
        let brute = (0..limit.min(32)).fold(Ext3::ZERO, |acc, i| acc ^ eq_at_index(&a, i));
        assert_eq!(eq_prefix_sum(&a, limit), brute, "limit {limit}");
    }
}

#[test]
fn index_bit_sum_matches_brute_force_on_non_power_of_two_counts() {
    let mut x = Xs(11);
    let mut ws = [0u8; 64 * EXT3_BYTES];
    let w: [Ext3; 64] = x.exts();
    for (k, &v) in w.iter().enumerate() {
        ws_put(&mut ws, 0, k, v);
    }
    for &(iv, count, base) in &[(0usize, 1usize, 0usize), (3, 5, 0), (3, 8, 13), (4, 11, 61), (5, 17, (1 << 40) - 3), (2, 3, usize::MAX >> 1)] {
        let r: [Ext3; 5] = x.exts();
        let r = &r[..iv];
        let brute = (0..count).fold(Ext3::ZERO, |acc, i| {
            let v = (base.wrapping_add(i)) as u64;
            let bits = (0..64).filter(|&k| (v >> k) & 1 == 1).fold(Ext3::ZERO, |s, k| s ^ w[k]);
            acc ^ eq_at_index(r, i) * bits
        });
        assert_eq!(eval_index_bit_sum(r, count, base, &ws, 0), brute, "iv {iv} count {count} base {base}");
    }
}

#[test]
fn affine_cluster_sum_matches_brute_force() {
    let mut x = Xs(23);
    let mut ws = std::vec![0u8; 4 * DP_CAP * EXT3_BYTES];
    for &(iv, count, s_odd, d_len, base_hi) in &[
        (0usize, 1usize, 1usize, 1usize, 0usize),
        (3, 8, 1, 1, 8),
        (3, 5, 3, 4, 5),
        (4, 13, 7, 2, 1),
        (2, 3, 5, 6, 0),
        (5, 32, 1, 3, 6),
        (5, 21, 93, 64, 17),
        (6, 64, 1, 1, 64),
    ] {
        let rho: [Ext3; 13] = x.exts();
        let r: [Ext3; 6] = x.exts();
        let r = &r[..iv];
        let init: std::vec::Vec<Ext3> = (0..d_len).map(|_| x.ext()).collect();
        for (k, &v) in init.iter().enumerate() {
            ws_put(&mut ws, 0, k, v);
        }
        let got = affine_cluster_sum(&mut ws, 0, r, count, &rho, base_hi, s_odd, d_len).unwrap();
        let mut brute = Ext3::ZERO;
        for (d, &c) in init.iter().enumerate() {
            for i in 0..count {
                brute ^= c * eq_at_index(r, i) * eq_at_index_in_range(&rho, base_hi + d + i * s_odd);
            }
        }
        assert_eq!(got, brute, "iv {iv} count {count} s_odd {s_odd} d_len {d_len} base {base_hi}");
    }
}

#[cfg(feature = "std")]
mod host {
    use std::vec;
    use std::vec::Vec;

    use super::*;
    use crate::keccak::HostKeccak256;
    use crate::prover::{
        SlbcProveError, encode_slbc_vk_payload, extend_slbc_witness, host_rows, host_rows_hold,
        LeanWprgBuilder, prove_slbc_for_sbf, prove_solana_slab_batch,
    };
    use crate::slab::{Crank, DEFAULT_ROW_CHUNK, verify_crank, verify_crank_step};
    use crate::wire::*;
    use crate::wprg::VkView;

    use crate::prover::{SlbcBlock as Blk, SlbcBuilder as Slbc, SlbcLin as Lin, SlbcRead as Read, SlbcTable as Tab};
    use crate::wprg::LeanShiftOp;

    /// Term `(index, tag, amount)`.
    type T = (u32, u8, u8);

    fn lin(c: u64, t: &[T]) -> Lin {
        Lin { constant: c, terms: t.iter().map(|&(i, tag, amt)| (i, LeanShiftOp::decode(tag, amt).unwrap())).collect() }
    }
    fn word(w: u32) -> Lin {
        Lin::word(w)
    }
    fn zero() -> Lin {
        Lin::default()
    }
    #[allow(non_snake_case)]
    fn Affine(off: u32, stride: u32) -> BlockRef {
        BlockRef::Affine { off, stride }
    }

    fn rotr(x: u64, s: u32) -> u64 {
        x.rotate_right(s)
    }
    fn rotr32(x: u64, s: u32) -> u64 {
        let lo = (x as u32).rotate_right(s) as u64;
        let hi = ((x >> 32) as u32).rotate_right(s) as u64;
        lo | (hi << 32)
    }

    const B1_COUNT: u32 = 5;
    const B1_STRIDE: u32 = 7;
    const B1_IDX: u32 = 3;
    const T1_OFF: u32 = 35;
    const H: u32 = 43;
    const V: u32 = 44;
    const P: u32 = 45;
    const Q: u32 = 46;
    const LO1: u32 = 47;
    const HI1: u32 = 48;
    const LO2: u32 = 49;
    const HI2: u32 = 50;
    const B2_OFF: u32 = 51;
    const Z: u32 = 59;
    const NW: u32 = 60;

    /// A v2 circuit exercising every lowering: a 5-instance odd-stride block with `Index` refs
    /// and tuple reads of a public 16-entry table, a 4-instance block reading a witness-slice
    /// table, a one-instance and an empty block, a flat witness-table read, and two `IntMul` rows
    /// (bare and non-bare operands).
    fn mixed_circuit(seed: u64) -> (Slbc, Vec<u64>) {
        let table0: Vec<u64> = {
            let mut t = Xs(0x5EED_1234);
            (0..32).map(|_| t.u64()).collect()
        };
        let mut x = Xs(seed | 1);
        let w = |off: u32| (off, 0u8, 0u8);
        let b1 = Blk {
            count: B1_COUNT,
            idx_base: B1_IDX,
            refs: (0..7).map(|k| Affine(k, B1_STRIDE)).chain([BlockRef::Index]).collect(),
            and_rows: vec![
                [word(0), word(1), word(2)],
                [zero(), zero(), lin(0x55, &[w(3), (0, 5, 7), (7, 1, 3)])],
                [lin(0, &[(1, 2, 5)]), lin(0, &[(2, 3, 63), (7, 4, 4)]), word(4)],
            ],
            reads: vec![Read { table: 0, addr: lin(0, &[w(7)]), vals: vec![word(5), lin(9, &[(6, 5, 1)])] }],
        };
        let b2 = Blk {
            count: 4,
            idx_base: 0,
            refs: vec![Affine(B2_OFF, 2), Affine(B2_OFF + 1, 2), BlockRef::Index],
            and_rows: vec![[word(0), word(1), lin(0, &[(2, 1, 1)])]],
            reads: vec![Read { table: 1, addr: lin(0, &[(0, 2, 1)]), vals: vec![lin(0, &[(2, 1, 2)])] }],
        };
        let b3 = Blk {
            count: 1,
            idx_base: 0,
            refs: vec![Affine(Z, 9)],
            and_rows: vec![[zero(), zero(), lin(0xABCD, &[w(0)])]],
            reads: vec![],
        };
        let b4 = Blk { count: 0, idx_base: 0, refs: vec![Affine(9_999, 1)], and_rows: vec![[word(0), word(0), word(0)]], reads: vec![] };
        let c = Slbc {
            num_words: NW,
            pub_words: vec![0, LO1, Z],
            and_rows: vec![[word(2), lin(u64::MAX, &[]), lin(0, &[w(2)])], [lin(0, &[w(P), w(Q)]), word(H), word(V)]],
            mul_rows: vec![
                [word(P), word(Q), word(LO1), word(HI1)],
                [lin(1, &[(P, 5, 3)]), lin(0, &[w(Q), w(P)]), word(LO2), lin(0, &[(HI2, 5, 5)])],
            ],
            tables: vec![
                Tab::Public { addr_bits: 4, tuple: 2, rows: table0.clone() },
                Tab::Witness { addr_bits: 3, tuple: 1, off: T1_OFF },
            ],
            reads: vec![Read { table: 1, addr: lin(0, &[(H, 2, 61)]), vals: vec![word(V)] }],
            blocks: vec![b1, b2, b3, b4],
        };

        let mut wv = vec![0u64; NW as usize];
        for r in 0..B1_COUNT {
            let base = (r * B1_STRIDE) as usize;
            let idx = (B1_IDX + r) as u64;
            let (a, b) = (x.u64(), x.u64());
            let cw = a & b;
            let e = (b >> 5) & (((cw as i64) >> 63) as u64 ^ rotr32(idx, 4));
            let t = idx as usize;
            wv[base..base + 7].copy_from_slice(&[
                a,
                b,
                cw,
                rotr(a, 7) ^ (idx << 3) ^ 0x55,
                e,
                table0[2 * t],
                (table0[2 * t + 1] ^ 9).rotate_left(1),
            ]);
        }
        for r in 0..8u64 {
            wv[(T1_OFF as u64 + r) as usize] = if r < 4 { r << 2 } else { x.u64() };
        }
        wv[H as usize] = (5u64 << 61) | (x.u64() >> 3);
        let (p, q) = (x.u64(), x.u64());
        wv[P as usize] = p;
        wv[Q as usize] = q;
        let m1 = p as u128 * q as u128;
        wv[LO1 as usize] = m1 as u64;
        wv[HI1 as usize] = (m1 >> 64) as u64;
        let m2 = (rotr(p, 3) ^ 1) as u128 * (q ^ p) as u128;
        wv[LO2 as usize] = m2 as u64;
        wv[HI2 as usize] = ((m2 >> 64) as u64).rotate_left(5);
        for r in 0..4u64 {
            let v = r << 1;
            wv[(B2_OFF as u64 + 2 * r) as usize] = v;
            wv[(B2_OFF as u64 + 2 * r + 1) as usize] = v | (x.u64() & !0b1110);
        }
        wv[Z as usize] = 0xABCD;
        // Flat rows `c_0 & !0 = c_0` and `(p ^ q) & h = v`; the flat read pins `v = slice[5]`.
        let v = (p ^ q) & wv[H as usize];
        wv[V as usize] = v;
        wv[(T1_OFF + 5) as usize] = v;
        (c, wv)
    }

    /// Run the `#![no_std]` crank over a host stage buffer until verified (or an error).
    fn host_verify(vk_payload: &[u8], proof: &crate::prover::ProvedSlab) -> Result<usize, u32> {
        host_verify_steps(vk_payload, proof).map(|v| v.len())
    }

    /// [`host_verify`], returning the crank step of every sub-step taken.
    fn host_verify_steps(vk_payload: &[u8], proof: &crate::prover::ProvedSlab) -> Result<Vec<u8>, u32> {
        host_verify_with_chunk(vk_payload, proof, DEFAULT_ROW_CHUNK)
    }

    /// A frozen host stage holding `proof`, its scratch and tail filled with junk.
    fn host_stage(vk: &VkView<'_>, proof: &crate::prover::ProvedSlab) -> Vec<u8> {
        let tail = vk.wprg.scratch_tail_bytes();
        let p = &proof.proof_bytes;
        let mut stage = vec![0u8; STAGE_PAYLOAD_OFF + p.len() + tail];
        stage[0..8].copy_from_slice(STAGE_MAGIC);
        stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&proof.vk_digest);
        stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&proof.statements_root);
        stage[STAGE_TIER] = proof.security_tier;
        stage[STAGE_PHASE] = PHASE_FROZEN;
        stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(p.len() as u32).to_le_bytes());
        stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&proof.batch_count.to_le_bytes());
        stage[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + p.len()].copy_from_slice(p);
        stage[STAGE_PAYLOAD_OFF + p.len()..].fill(0xA5);
        // Scratch is not trusted to arrive zeroed either.
        stage[STAGE_SCRATCH_OFF..STAGE_PAYLOAD_OFF].fill(0x5A);
        stage
    }

    fn host_verify_with_chunk(
        vk_payload: &[u8], proof: &crate::prover::ProvedSlab, chunk: usize,
    ) -> Result<Vec<u8>, u32> {
        let vk = VkView::parse(vk_payload).expect("payload parses");
        let mut stage = host_stage(&vk, proof);
        let mut steps = Vec::new();
        loop {
            steps.push(stage[STAGE_CRANK_STEP]);
            // Exercise an override after the weight scan already has a nonzero cursor.
            let first = stage[STAGE_ROW_CURSOR..STAGE_ROW_CURSOR + 4] == [0; 4];
            let request = if chunk == usize::MAX && first { 1 } else { chunk };
            if verify_crank_step(&HostKeccak256, &vk, &mut stage, request)? {
                break;
            }
            assert!(steps.len() < 20_000, "crank does not terminate");
        }
        Ok(steps)
    }

    /// Counted cranks at `budget` until verified; returns how many cranks it took.
    fn host_verify_counted(
        vk_payload: &[u8], proof: &crate::prover::ProvedSlab, budget: u64,
    ) -> Result<usize, u32> {
        let vk = VkView::parse(vk_payload).expect("payload parses");
        let mut stage = host_stage(&vk, proof);
        for cranks in 1..20_000 {
            if verify_crank(&HostKeccak256, &vk, &mut stage, u8::MAX as usize, Crank::Counted { budget })? {
                return Ok(cranks);
            }
        }
        panic!("counted cranks do not terminate");
    }

    /// The counted crank verifies both mixed circuits (scratch tail with `IntMul` index rows,
    /// and fixed scratch) at every budget: with none each crank still does one unit, and a
    /// larger budget packs more work into fewer cranks.
    #[test]
    fn counted_cranks_verify_at_every_budget() {
        let (tailed, wv) = mixed_circuit(0x77);
        let (mut fixed, wv_fixed) = mixed_circuit(0x77);
        fixed.mul_rows.clear();
        for (c, w) in [(tailed, wv), (fixed, wv_fixed)] {
            let out = prove_slbc_for_sbf(&c.encode(), &[&w], &[7; 32]).expect("proves");
            let cranks: Vec<usize> = [0, 300_000, crate::meter::METER.budget, u64::MAX]
                .into_iter()
                .map(|budget| host_verify_counted(&out.vk_payload, &out.proved, budget).expect("verifies"))
                .collect();
            assert!(cranks[3] < cranks[2] && cranks[2] < cranks[0], "{cranks:?}");
            for at in [out.proved.proof_bytes.len() / 3, out.proved.proof_bytes.len() / 2] {
                let mut bad = clone_proved(&out.proved);
                bad.proof_bytes[at] ^= 0x10;
                let counted = host_verify_counted(&out.vk_payload, &bad, crate::meter::METER.budget);
                assert!(counted.is_err(), "flip at {at} must be rejected");
            }
        }
    }

    /// A flat circuit whose rows read fields of earlier words on every side: row `r` of `rows` makes word
    /// `8 + r` as `(A & B) ^ C`, where `A` is a field and a rotation, `B` two fields, one of which may read
    /// past bit 63, and `C` a field and a shift. Every fifth row on, five rows form a chi cycle of eleven
    /// terms a side, one of them a field, so that the cycle's shared path meets them too.
    fn field_circuit(rows: usize, seed: u64) -> (Vec<u8>, Vec<u64>) {
        use LeanShiftOp::*;
        let mut x = Xs(seed | 1);
        let mut b = LeanWprgBuilder::new(8);
        let mut wv: Vec<u64> = (0..8).map(|_| x.u64()).collect();
        let eval = |wv: &[u64], ts: &[(usize, LeanShiftOp)]| ts.iter().fold(0, |s, &(w, op)| s ^ op.apply(wv[w]));
        while wv.len() < 8 + rows {
            let at = wv.len();
            let field = |x: &mut Xs| {
                let v = x.u64();
                (v as usize % at, Field((v >> 20) as u8 & 63, (v >> 40) as u8 & 63))
            };
            if at % 10 == 3 && at + 5 <= 8 + rows {
                let sides: Vec<Vec<(usize, LeanShiftOp)>> = (0..5)
                    .map(|_| {
                        let mut ts = vec![field(&mut x)];
                        ts.extend((0..10).map(|k| (x.u64() as usize % at, Rotr64(if k < 5 { 7 } else { 41 }))));
                        ts
                    })
                    .collect();
                for j in 0..5 {
                    let out = b.alloc_word();
                    let (p, q, r) = (&sides[j], &sides[(j + 1) % 5], &sides[(j + 4) % 5]);
                    wv.push((!eval(&wv, p) & eval(&wv, q)) ^ eval(&wv, r));
                    let mut c = vec![(out, Id)];
                    c.extend_from_slice(r);
                    b.push_row(u64::MAX, p.clone(), 0, q.clone(), 0, c);
                }
            } else {
                let out = b.alloc_word();
                let p = vec![field(&mut x), (at - 1, Rotr64(9))];
                let q = vec![field(&mut x), (at - 1, Field(40, 63))];
                let mut c = vec![field(&mut x), (at - 2, Srl(3))];
                wv.push((eval(&wv, &p) & eval(&wv, &q)) ^ eval(&wv, &c));
                c.push((out, Id));
                b.push_row(0, p, 0, q, 0, c);
            }
        }
        (b.encode(), wv)
    }

    /// Fields through both flat paths: in fixed scratch, where shifts are summed by key, and with a
    /// scratch tail, where the other shifts have buckets and fields none. A proof verifies through fixed and
    /// counted cranks, and not under a key in which one field is a bit longer.
    #[test]
    fn fields_verify_in_fixed_scratch_and_beside_the_buckets() {
        for (rows, tailed) in [(60usize, false), (600, true), (1100, true)] {
            let (wprg, wv) = field_circuit(rows, 0xF1E1D + rows as u64);
            let (payload, _) = crate::prover::encode_vk_payload(&wprg, &[], &[]);
            let vk = VkView::parse(&payload).expect("parses");
            assert_eq!(vk.wprg.needs_scratch_tail(), tailed);
            assert!(vk.wprg.eval_check(&wv));
            let proved = crate::prover::prove_solana_slab(&payload, &wv, &[(0, wv[0])], &[5; 32]);
            host_verify(&payload, &proved).expect("fixed cranks verify");
            for budget in [0, crate::meter::METER.budget, u64::MAX] {
                host_verify_counted(&payload, &proved, budget).expect("counted cranks verify");
            }
            // The last field shorter than a word is one bit longer in the key. The transcript is the proof's
            // own, so that nothing but the weights can tell.
            let mut other = wprg.clone();
            let terms = vk.wprg.terms_base();
            let at = (0..vk.wprg.total_terms).rev().map(|t| terms + 6 * t + 4).find(|&at| (0x40..0x7F).contains(&other[at]));
            other[at.expect("a field")] += 1;
            let (payload, _) = crate::prover::encode_vk_payload(&other, &[], &[]);
            assert!(host_verify(&payload, &proved).is_err(), "{rows} rows");
        }
    }

    /// Seven blocks over 600 words: five with one rotation template (instance counts 4, 2, 3, 2, 1,
    /// first words 3, 131, 195, 291, 419, all 3 modulo 16, stride 32; the template has a
    /// constant), a shifted-word block between them that only the generic path takes (stride 3),
    /// and the template again at a first word 5 modulo 16. Rotation classes: {0, 1, 3, 4} (four,
    /// the most one class takes), {5}, {6}; the generic block 2 sits between them in key order.
    fn shared_template_circuit(seed: u64) -> (Slbc, Vec<u64>) {
        const NW: u32 = 600;
        let rot = |c: u32, s: u8| (c, 5u8, s);
        let tpl = || {
            vec![
                [lin(0, &[rot(0, 7), (1, 0, 0)]), word(2), lin(0x55, &[(3, 0, 0)])],
                [word(3), lin(0, &[rot(4, 13)]), word(5)],
                [lin(0, &[(1, 0, 0), rot(5, 1)]), word(0), word(6)],
            ]
        };
        let rot_block = |off: u32, count: u32| Blk {
            count,
            idx_base: 0,
            refs: (0..7).map(|c| Affine(off + c, 32)).collect(),
            and_rows: tpl(),
            reads: vec![],
        };
        let shifted = Blk {
            count: 2,
            idx_base: 0,
            refs: (0..3).map(|c| Affine(400 + c, 3)).collect(),
            and_rows: vec![[lin(0, &[(0, 1, 3)]), word(1), word(2)]],
            reads: vec![],
        };
        let rot_blocks = [(3u32, 4u32), (131, 2), (195, 3), (291, 2), (357, 2), (419, 1)];
        let mut blocks: Vec<Blk> = rot_blocks.iter().map(|&(off, count)| rot_block(off, count)).collect();
        blocks.insert(2, shifted);
        let c = Slbc {
            num_words: NW,
            pub_words: vec![0],
            and_rows: vec![],
            mul_rows: vec![],
            tables: vec![],
            reads: vec![],
            blocks,
        };
        let mut x = Xs(seed | 1);
        let mut wv = vec![0u64; NW as usize];
        for (off, count) in rot_blocks {
            for k in 0..count {
                let w = &mut wv[(off + 32 * k) as usize..(off + 32 * k + 7) as usize];
                let (a, b, d, e) = (x.u64(), x.u64(), x.u64(), x.u64());
                let c3 = ((rotr(a, 7) ^ b) & d) ^ 0x55;
                let c5 = c3 & rotr(e, 13);
                let c6 = (b ^ rotr(c5, 1)) & a;
                w.copy_from_slice(&[a, b, d, c3, e, c5, c6]);
            }
        }
        for k in 0..2usize {
            let at = 400 + 3 * k;
            let (a, b) = (x.u64(), x.u64());
            wv[at..at + 3].copy_from_slice(&[a, b, (a << 3) & b]);
        }
        (c, wv)
    }

    /// Rotation classes: blocks with one template contract together, at most three a class, only
    /// with first words equal modulo 16, and generic blocks between them keep their own path; the
    /// static blocks with the template's constants share one constant sum (one of them with three
    /// instances, a prefix sum short of its cube). A proof of the shared-template circuit
    /// verifies through fixed and counted cranks at every budget, and a changed proof byte is
    /// refused.
    #[test]
    fn rotation_classes_verify_at_every_budget() {
        let (c, wv) = shared_template_circuit(0x5A5);
        let bytes = c.encode();
        let (payload, _) = encode_slbc_vk_payload(&bytes).expect("lowers");
        let vk = VkView::parse(&payload).expect("parses");
        assert!(vk.wprg.needs_scratch_tail());
        let s = vk.slbc.expect("slbc view");
        assert_eq!(s.n_blocks, 7);
        let classes: Vec<_> = (0..7).map(|b| crate::slab::rotation_class_bits(&s, b)).collect();
        assert_eq!(
            classes,
            [Some(0b11011), Some(0b1011010), None, Some(0b1011000), Some(0b1010000), Some(0b100000), Some(0b1000000)]
        );
        let ext = extend_slbc_witness(&bytes, &wv).expect("extends");
        assert!(host_rows_hold(&host_rows(&vk), &ext), "honest witness satisfies the lowering");
        let out = prove_slbc_for_sbf(&bytes, &[&wv], &[9; 32]).expect("proves");
        host_verify(&out.vk_payload, &out.proved).expect("fixed cranks verify");
        let cranks: Vec<usize> = [0, 300_000, crate::meter::METER.budget, u64::MAX]
            .into_iter()
            .map(|budget| host_verify_counted(&out.vk_payload, &out.proved, budget).expect("verifies"))
            .collect();
        assert!(cranks[3] < cranks[2] && cranks[2] <= cranks[1] && cranks[1] < cranks[0], "{cranks:?}");
        for at in [out.proved.proof_bytes.len() / 3, out.proved.proof_bytes.len() / 2] {
            let mut bad = clone_proved(&out.proved);
            bad.proof_bytes[at] ^= 0x10;
            assert!(host_verify_counted(&out.vk_payload, &bad, crate::meter::METER.budget).is_err());
        }
    }

    /// Without its source a payload is to a check what it was: the same header, public words, rows and blocks.
    #[test]
    fn a_key_without_its_source_is_read_as_the_whole_one() {
        let bytes = mixed_circuit(0x77).0.encode();
        let (whole, _) = encode_slbc_vk_payload(&bytes).expect("lowers");
        let mut slim = whole.clone();
        let n = crate::slbc::drop_source(&mut slim).unwrap();
        slim.truncate(n);
        let (a, b) = (VkView::from_frozen(&whole).unwrap(), VkView::from_frozen(&slim).unwrap());
        let (x, y) = (a.slbc.unwrap(), b.slbc.unwrap());
        assert_eq!(whole.len() - slim.len(), bytes.len() - x.hdr.and_off);
        assert_eq!((x.hdr, x.ext_words, x.row_span, x.flat_base, x.flat_vars, x.n_blocks), (y.hdr, y.ext_words, y.row_span, y.flat_base, y.flat_vars, y.n_blocks));
        assert!(x.hdr.n_pub > 0 && (0..x.hdr.n_pub).all(|p| x.hdr.pub_word(x.slbc, p) == y.hdr.pub_word(y.slbc, p)));
        assert_eq!(a.wprg.raw(), b.wprg.raw());
        assert!((0..x.n_blocks).all(|i| x.block(i).unwrap().template() == y.block(i).unwrap().template()));
        // It is no key to be checked any more, and a second time there is nothing to take out.
        assert!(VkView::parse(&slim).is_none());
        assert_eq!(crate::slbc::drop_source(&mut slim), Some(n));
        assert_eq!(crate::slbc::drop_source(&mut [0; 64]), None);
    }

    /// Every step of a check leaves the same stage whether its key has the source or not, for each form of circuit and both versions. So a source that goes between any two steps changes nothing.
    #[test]
    fn a_check_goes_on_without_the_source_from_any_step() {
        let (tailed, wv) = mixed_circuit(0x77);
        let mut fixed = tailed.clone();
        fixed.mul_rows.clear();
        let (banks, wb) = shared_template_circuit(0x5A5);
        let flat = Slbc { num_words: 3, pub_words: vec![2, 0], and_rows: vec![[word(0), word(1), word(2)]], ..Default::default() };
        let mul = Slbc { num_words: 4, pub_words: vec![2, 3], mul_rows: vec![[word(0), word(1), word(2), word(3)]], ..Default::default() };
        let (_, other) = mixed_circuit(0x9191);
        let forms: [(&str, &Slbc, Vec<&[u64]>); 6] = [
            ("tailed", &tailed, vec![&wv]),
            ("fixed", &fixed, vec![&wv]),
            ("two statements", &fixed, vec![&wv, &other]),
            ("banks", &banks, vec![&wb]),
            ("version 1", &flat, vec![&[6, 3, 2]]),
            ("version 1, products", &mul, vec![&[7, 9, 63, 0]]),
        ];
        for (name, c, w) in forms {
            let out = prove_slbc_for_sbf(&c.encode(), &w, &[7; 32]).expect(name);
            let mut slim = out.vk_payload.clone();
            let n = crate::slbc::drop_source(&mut slim).unwrap();
            assert!(n < slim.len(), "{name}: nothing to drop");
            slim.truncate(n);
            let (a, b) = (VkView::from_frozen(&out.vk_payload).unwrap(), VkView::from_frozen(&slim).unwrap());
            for layout in [0, COMPACT_SHARED, COMPACT_SHARED_ROOMY] {
                assert_eq!(slab_tail_len(&a, out.proved.security_tier, layout), slab_tail_len(&b, out.proved.security_tier, layout), "{name}");
            }
            let (mut x, mut y) = (host_stage(&a, &out.proved), host_stage(&b, &out.proved));
            let mut steps = 0;
            loop {
                let done = verify_crank_step(&HostKeccak256, &a, &mut x, DEFAULT_ROW_CHUNK).expect(name);
                assert_eq!(verify_crank_step(&HostKeccak256, &b, &mut y, DEFAULT_ROW_CHUNK), Ok(done), "{name}, step {steps}");
                assert!(x == y, "{name}, step {steps}");
                steps += 1;
                if done {
                    break;
                }
                assert!(steps < 20_000);
            }
        }
    }

    #[test]
    fn slbc_mixed_v2_lowering_unrolls_to_satisfied_rows() {
        let (c, wv) = mixed_circuit(0x77);
        let bytes = c.encode();
        let (payload, _) = encode_slbc_vk_payload(&bytes).expect("lowers");
        let vk = VkView::parse(&payload).expect("parses");
        let s = vk.slbc.expect("slbc view");
        // IntMul blocks first (one per row), then the three non-empty SLBC blocks.
        assert_eq!(s.n_blocks, 2 + 3);
        assert_eq!(s.block(2).unwrap().count, B1_COUNT as usize);
        let ext = extend_slbc_witness(&bytes, &wv).expect("extends");
        assert_eq!(ext.len(), s.ext_words);
        assert_eq!(ext.capacity(), s.ext_words);
        let rows = host_rows(&vk);
        assert_eq!(rows.len(), s.row_span);
        assert!(host_rows_hold(&rows, &ext), "honest witness satisfies the lowering");
        for k in 0..wv.len() {
            let mut bad = wv.clone();
            bad[k] = !bad[k];
            let ok = extend_slbc_witness(&bytes, &bad).map(|e| host_rows_hold(&rows, &e)).unwrap_or(false);
            let idx = k as u32;
            let expected = match idx {
                H => {
                    let addr = (bad[k] >> 61) as usize;
                    let v = bad[V as usize];
                    (bad[P as usize] ^ bad[Q as usize]) & bad[k] == v && bad[T1_OFF as usize + addr] == v
                }
                B2_OFF..Z if (idx - B2_OFF) % 2 == 1 => bad[k - 1] & bad[k] == bad[k - 1],
                _ => [T1_OFF + 4, T1_OFF + 6, T1_OFF + 7].contains(&idx),
            };
            assert_eq!(ok, expected, "complementing word {k}");
        }
        // The shift address and the masked flat AND constrain different bits of H.
        // Check a free and a pinned bit of each partially constrained operand.
        for (idx, mask) in core::iter::once((H, (wv[P as usize] ^ wv[Q as usize]) | (7 << 61)))
            .chain((0..4).map(|r| (B2_OFF + 2 * r + 1, (r as u64) << 1)))
        {
            for (bits, expected) in [(mask, false), (!mask, true)] {
                if bits == 0 { continue; }
                let mut changed = wv.clone();
                changed[idx as usize] ^= 1 << bits.trailing_zeros();
                let ext = extend_slbc_witness(&bytes, &changed).unwrap();
                assert_eq!(host_rows_hold(&rows, &ext), expected, "word {idx}, mask {mask:#x}");
            }
        }
    }

    // An unused public table grows the canonical key without inflating the proof domain.
    // Keep the source just below the limit so only the lowered payload crosses it.
    fn slbc_key_near(limit: usize) -> Vec<u8> {
        let mut c = Slbc {
            num_words: 3,
            pub_words: vec![2],
            and_rows: vec![[word(0), word(1), word(2)]],
            ..Default::default()
        };
        if limit != 0 {
            let tuple = (limit - c.encode().len() - 9) / 16;
            c.tables.push(Tab::Public { addr_bits: 1, tuple: tuple as u32, rows: vec![7; 2 * tuple] });
        }
        let bytes = c.encode();
        assert!(limit == 0 || bytes.len() <= limit);
        bytes
    }

    #[test]
    fn slbc_sbf_digest_matches_frozen_key_and_crank() {
        use crate::keccak::{SBF_VK_SINGLE_HASH_LIMIT, host_keccak256, sbf_vk_leaf, sbf_vk_root};
        use crate::pcs::SolanaSecurityTier::{Everyday80, Standard128};
        use crate::prover::{prove_slbc_for_sbf_with_tier, verify_solana_slab_host_min_tier};

        for (limit, tier) in [(0, Everyday80), (SBF_VK_SINGLE_HASH_LIMIT, Standard128)] {
            let bytes = slbc_key_near(limit);
            let (payload, flat) = encode_slbc_vk_payload(&bytes).unwrap();
            assert_eq!(flat, host_keccak256(&payload));
            let mut out = prove_slbc_for_sbf_with_tier(&bytes, &[&[3, 6, 2]], tier, &[9; 32]).unwrap();
            assert_eq!(out.vk_payload, payload);
            let pin = if limit == 0 {
                assert!(payload.len() <= SBF_VK_SINGLE_HASH_LIMIT);
                flat
            } else {
                assert!(payload.len() > SBF_VK_SINGLE_HASH_LIMIT && payload.len() <= MAX_VK_BYTES);
                let left = sbf_vk_leaf(&HostKeccak256, &payload, false);
                let right = sbf_vk_leaf(&HostKeccak256, &payload, true);
                let root = sbf_vk_root(&HostKeccak256, payload.len(), &left, &right);
                assert_ne!(root, flat);
                root
            };
            assert_eq!(out.proved.vk_digest, pin);
            assert_eq!(verify_solana_slab_host_min_tier(&payload, &out.proved, tier), Ok(tier));
            for len in [63, max_proof_bytes_for_tier(out.proved.security_tier).unwrap() + 1] {
                let mut bad = out.proved.clone();
                bad.proof_bytes.resize(len, 0);
                assert_eq!(crate::prover::verify_solana_slab_host(&payload, &bad), Err(ERR_PROOF_FORMAT));
            }
            if pin != flat {
                out.proved.vk_digest = flat;
                assert!(verify_solana_slab_host_min_tier(&payload, &out.proved, tier).is_err());

                // Generic proofs retain the flat digest even with a native tier.
                let generic = prove_solana_slab_batch(&payload, &[&[3, 6, 2]], &[&[(2, 2)]], &[9; 32]);
                assert_eq!(generic.vk_digest, flat);
                assert_eq!(verify_solana_slab_host_min_tier(&payload, &generic, Everyday80), Ok(Everyday80));
            }
        }
    }

    #[test]
    fn slbc_sbf_rejects_unsupported_tier_key_and_batch() {
        use crate::pcs::SolanaSecurityTier::{EvmJohnson106, EvmJohnson128, EvmUnique80};
        use crate::prover::prove_slbc_for_sbf_with_tier;

        let unsupported = Some(SlbcProveError::Circuit(SlbcError::Unsupported));
        let small = slbc_key_near(0);
        for tier in [EvmUnique80, EvmJohnson106, EvmJohnson128] {
            assert_eq!(prove_slbc_for_sbf_with_tier(&small, &[&[3, 6, 2]], tier, &[9; 32]).err(), unsupported);
        }
        let too_big = slbc_key_near(MAX_VK_BYTES);
        assert_eq!(prove_slbc_for_sbf(&too_big, &[&[3, 6, 2]], &[9; 32]).err(), unsupported);
        let wide = Slbc { num_words: 1 << crate::wprg::MAX_WORD_VARS, ..Default::default() };
        let w = vec![0; wide.num_words as usize];
        assert_eq!(prove_slbc_for_sbf(&wide.encode(), &[&w, &w], &[9; 32]).err(), Some(SlbcProveError::BatchSize));
    }

    #[test]
    fn slbc_mixed_v2_proves_and_cranks_single_and_batched() {
        let (c, wv) = mixed_circuit(0x77);
        let bytes = c.encode();
        let out = prove_slbc_for_sbf(&bytes, &[&wv], &[7; 32]).expect("proves");
        let steps = host_verify_steps(&out.vk_payload, &out.proved).expect("single statement verifies");
        let vk = VkView::parse(&out.vk_payload).unwrap();
        for chunk in [0, usize::MAX] {
            host_verify_with_chunk(&out.vk_payload, &out.proved, chunk).expect("alternate schedule verifies");
        }
        // The two `IntMul` record runs (`2 * 520` words) put this circuit above `2^9` words.
        assert!(vk.wprg.needs_scratch_tail());
        for st in [crate::slab::STEP_OUTER_EQ, crate::slab::STEP_WEIGHT_FOLD, crate::slab::STEP_SLIR_CONST, crate::slab::STEP_SLIR_WEIGHTS] {
            assert!(steps.contains(&st), "crank must take step {st}");
        }
        assert!(!steps.contains(&crate::slab::STEP_SHOUT_T), "SLBC reads are rows, not the ShoutRead argument");

        // Without `IntMul` rows the circuit fits the fixed scratch and weighs flat rows directly.
        let (mut small, wv_small) = mixed_circuit(0x77);
        small.mul_rows.clear();
        let bytes = small.encode();
        let out = prove_slbc_for_sbf(&bytes, &[&wv_small], &[8; 32]).expect("proves");
        let vk = VkView::parse(&out.vk_payload).unwrap();
        assert!(!vk.wprg.needs_scratch_tail());
        let steps = host_verify_steps(&out.vk_payload, &out.proved).expect("fixed-scratch circuit verifies");
        host_verify_with_chunk(&out.vk_payload, &out.proved, usize::MAX).expect("fixed-scratch override verifies");
        for st in [crate::slab::STEP_WPRG_WEIGHTS, crate::slab::STEP_SLIR_CONST, crate::slab::STEP_SLIR_WEIGHTS] {
            assert!(steps.contains(&st), "crank must take step {st}");
        }
        assert_eq!(out.pub_words[0][1], (LO1 as u16, wv[LO1 as usize]));

        let (_, wv2) = mixed_circuit(0x9191);
        assert_ne!(wv2, wv);
        let out2 = prove_slbc_for_sbf(&bytes, &[&wv, &wv2], &[9; 32]).expect("proves batch");
        host_verify(&out2.vk_payload, &out2.proved).expect("B = 2 verifies");
    }

    #[test]
    fn slbc_tampered_witness_and_proof_are_rejected() {
        let (c, wv) = mixed_circuit(0x77);
        let bytes = c.encode();
        let mut bad = wv.clone();
        bad[2] ^= 4;
        assert!(matches!(prove_slbc_for_sbf(&bytes, &[&bad], &[1; 32]), Err(SlbcProveError::Unsatisfied(0))));

        let out = prove_slbc_for_sbf(&bytes, &[&wv], &[3; 32]).unwrap();
        let p = &out.proved.proof_bytes;
        for at in [PROOF_HEADER_FLIP, p.len() / 3, p.len() / 2, p.len() - 9] {
            let mut t = clone_proved(&out.proved);
            t.proof_bytes[at] ^= 0x10;
            assert!(host_verify(&out.vk_payload, &t).is_err(), "flip at {at} must be rejected");
        }

        // A statement that does not name exactly the circuit's `pubIoWords` is refused.
        let ext = extend_slbc_witness(&bytes, &wv).unwrap();
        let fewer = [(0u16, ext[0]), (LO1 as u16, ext[LO1 as usize])];
        let forged = prove_solana_slab_batch(&out.vk_payload, &[&ext], &[&fewer], &[5; 32]);
        assert_eq!(host_verify(&out.vk_payload, &forged), Err(ERR_PUBLIC_IO_MISMATCH));
        let other = [(0u16, ext[0]), (LO2 as u16, ext[LO2 as usize]), (Z as u16, ext[Z as usize])];
        let forged = prove_solana_slab_batch(&out.vk_payload, &[&ext], &[&other], &[5; 32]);
        assert_eq!(host_verify(&out.vk_payload, &forged), Err(ERR_PUBLIC_IO_MISMATCH));
    }

    const PROOF_HEADER_FLIP: usize = crate::slab::PROOF_HEADER_BYTES + 40;

    fn clone_proved(p: &crate::prover::ProvedSlab) -> crate::prover::ProvedSlab {
        crate::prover::ProvedSlab {
            proof_bytes: p.proof_bytes.clone(),
            vk_digest: p.vk_digest,
            statements_root: p.statements_root,
            batch_count: p.batch_count,
            security_tier: p.security_tier,
        }
    }

    #[test]
    fn slbc_scratch_tail_circuit_roundtrip() {
        // Above `2^9` words and flat rows: tables, buckets and the block workspace live in the
        // stage's scratch tail.
        let (mut c, mut wv) = mixed_circuit(0x31);
        c.num_words = 1_100;
        wv.resize(1_100, 0);
        for k in 0..600u32 {
            wv[(NW + k) as usize] = (k as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            c.and_rows.push([word(NW + k), lin(0, &[(Z, 0, 0)]), lin(0xABCD & (k as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15), &[])]);
        }
        let bytes = c.encode();
        let out = prove_slbc_for_sbf(&bytes, &[&wv], &[11; 32]).expect("proves");
        let vk = VkView::parse(&out.vk_payload).unwrap();
        assert!(vk.wprg.needs_scratch_tail() && vk.wprg.num_and_rows > 512);
        let steps = host_verify_steps(&out.vk_payload, &out.proved).expect("verifies");
        for st in [crate::slab::STEP_OUTER_EQ, crate::slab::STEP_WEIGHT_FOLD, crate::slab::STEP_SLIR_CONST, crate::slab::STEP_SLIR_WEIGHTS] {
            assert!(steps.contains(&st), "tailed crank must take step {st}");
        }
        let mut bad = clone_proved(&out.proved);
        let at = bad.proof_bytes.len() / 4;
        bad.proof_bytes[at] ^= 2;
        assert!(host_verify(&out.vk_payload, &bad).is_err());
    }

    #[test]
    fn slbc_intmul_only_circuit_covers_full_width_products() {
        // `lo:hi = a * b` for operands at the extremes, every flat row lowered into one block.
        let c = Slbc {
            num_words: 4,
            pub_words: vec![2, 3],
            mul_rows: vec![[word(0), word(1), word(2), word(3)]],
            ..Default::default()
        };
        let bytes = c.encode();
        for (a, b) in [(u64::MAX, u64::MAX), (0, u64::MAX), (1 << 63, 3), (0xDEAD_BEEF_0123_4567, 0x89AB_CDEF_7654_3210)] {
            let m = a as u128 * b as u128;
            let wv = [a, b, m as u64, (m >> 64) as u64];
            let out = prove_slbc_for_sbf(&bytes, &[&wv], &[0xAB; 32]).expect("honest product proves");
            host_verify(&out.vk_payload, &out.proved).expect("verifies");
            let wrong = [a, b, m as u64, ((m >> 64) as u64) ^ 1];
            assert!(prove_slbc_for_sbf(&bytes, &[&wrong], &[1; 32]).is_err());
        }
    }

    #[test]
    fn slbc_freeze_in_small_budgets_matches_one_pass() {
        let (c, _) = mixed_circuit(0x77);
        let mut c = c;
        // Enough flat rows that a small budget takes several calls.
        for k in 0..40u32 {
            c.and_rows.push([word(k % 30), word((k + 1) % 30), lin(0, &[(k % 30, 0, 0), ((k + 1) % 30, 0, 0)])]);
        }
        let bytes = c.encode();
        let (payload, _) = encode_slbc_vk_payload(&bytes).unwrap();
        let mut st = SlbcFreeze::START;
        let mut calls = 0;
        while !slbc_freeze_step(&payload, &mut st, 7).unwrap() {
            calls += 1;
        }
        assert!(calls >= 5, "budgeted freeze took {calls} extra calls");
        // A term budget is soft within one row. A tiny budget still advances
        // by at least one complete flat row per call.
        for budget in [1, 2, usize::MAX] {
            let mut cursor = SlbcFreeze::START;
            assert!((0..=c.and_rows.len()).any(|_| slbc_freeze_step(&payload, &mut cursor, budget).unwrap()));
        }

        // Any change to the uploaded lowering is caught, whether in flat rows or blocks.
        let slir_at = 4 + bytes.len();
        for at in [slir_at + 9, slir_at + 40, payload.len() - 7, payload.len() - 200, slir_at + 300] {
            let mut bad = payload.clone();
            bad[at] ^= 1;
            let mut st = SlbcFreeze::START;
            let res = loop {
                match slbc_freeze_step(&bad, &mut st, 7) {
                    Ok(true) => break Ok(()),
                    Ok(false) => continue,
                    Err(e) => break Err(e),
                }
            };
            assert!(res.is_err(), "flip at {at} must fail the freeze");
        }
    }

    #[test]
    fn plain_bank_freeze_resumes_after_empty_source_blocks() {
        let mut blocks = vec![Blk {
            count: 2,
            idx_base: 0,
            refs: vec![Affine(0, 1)],
            and_rows: vec![[word(0), word(0), word(0)]],
            reads: vec![],
        }; 12];
        blocks[0].count = 0;
        blocks[4].and_rows.clear();
        blocks[8].count = 0;
        let mut circuit = Slbc { num_words: 2, blocks, ..Slbc::default() };
        // Check both the all-block case and the transition from a
        // multi-call flat region into the independent template bank.
        for n in [0, 530] {
            circuit.and_rows = vec![[word(0), word(0), word(0)]; n];
            let (payload, _) = encode_slbc_vk_payload(&circuit.encode()).unwrap();
            let run = |p: &[u8]| -> Res<SlbcFreeze> {
                let mut st = SlbcFreeze::START;
                for _ in 0..10 {
                    if slbc_freeze_step(p, &mut st, FREEZE_SLBC_TERM_CHUNK)? {
                        return Ok(st);
                    }
                }
                panic!("freeze did not terminate");
            };
            let st = run(&payload).unwrap();
            assert_eq!((st.rows_checked, st.source_blocks, st.emitted_blocks), (n, 12, 9));
            let mut bad = payload.clone();
            *bad.last_mut().unwrap() ^= 1;
            assert!(run(&bad).is_err(), "late lowering mismatch must fail");
        }
    }

    /// A block whose single template row is over the crank's per-step work budget would
    /// freeze and then never crank under 1.4M CU. The freeze refuses it; normal blocks still freeze
    /// and every row of them fits one sub-step.
    #[test]
    fn slbc_freeze_refuses_a_row_over_the_crank_step_budget() {
        let freeze = |c: &Slbc| -> Result<Vec<u8>, SlbcError> {
            let (payload, _) = encode_slbc_vk_payload(&c.encode())?;
            let mut st = SlbcFreeze::START;
            while !slbc_freeze_step(&payload, &mut st, usize::MAX)? {}
            Ok(payload)
        };
        let (base, _) = mixed_circuit(0x77);
        let payload = freeze(&base).expect("the mixed circuit freezes");
        let vk = VkView::parse(&payload).unwrap();
        let s = vk.slbc.unwrap();
        for b in 0..s.n_blocks {
            let blk = s.block(b).unwrap();
            for t in 0..blk.n_rows {
                let (cw, ww) = blk.row_work(t);
                assert!(cw <= SLIR_STEP_WORK && ww <= SLIR_STEP_WORK);
            }
            for phase in 0..2 {
                let mut t = 0;
                while t < blk.n_rows {
                    let (end, work) =
                        blk.row_run_end(t, crate::slab::SLIR_TPL_ROWS_PER_STEP, phase, SLIR_STEP_WORK);
                    assert!(end > t, "every sub-step makes progress");
                    assert!(end == t + 1 || work <= SLIR_STEP_WORK);
                    t = end;
                }
            }
        }

        // One row with `idx_terms` terms on the `Index` ref, each a distinct shift of it.
        let heavy = |idx_terms: u8| {
            let (mut c, _) = mixed_circuit(0x77);
            let terms: Vec<T> = (0..idx_terms).map(|k| (1u32, 5u8, k)).collect();
            c.blocks.push(Blk {
                count: 2,
                idx_base: 0,
                refs: vec![Affine(0, 1), BlockRef::Index],
                and_rows: vec![[lin(0, &terms), zero(), zero()]],
                reads: vec![],
            });
            c
        };
        let max_idx = (SLIR_STEP_WORK - SLIR_ROW_WORK) / SLIR_INDEX_TERM_WORK;
        assert!(freeze(&heavy(max_idx as u8)).is_ok(), "a row exactly at the budget freezes");
        assert_eq!(freeze(&heavy(max_idx as u8 + 1)).unwrap_err(), SlbcError::Unsupported);
    }

    #[test]
    fn slbc_malformed_and_unsupported_wire_is_rejected() {
        let (c, _) = mixed_circuit(0x77);
        let good = c.encode();
        assert!(encode_slbc_vk_payload(&good).is_ok());
        let enc = |f: &dyn Fn(&mut Slbc)| {
            let (mut c, _) = mixed_circuit(0x77);
            f(&mut c);
            encode_slbc_vk_payload(&c.encode())
        };
        assert_eq!(encode_slbc_vk_payload(&good[..good.len() - 1]).err(), Some(SlbcError::Malformed));
        let mut trailing = good.clone();
        trailing.push(0);
        assert_eq!(encode_slbc_vk_payload(&trailing).err(), Some(SlbcError::Malformed));
        let mut magic = good.clone();
        magic[0] = b'X';
        assert_eq!(encode_slbc_vk_payload(&magic).err(), Some(SlbcError::Malformed));
        let mut ver = good.clone();
        ver[4] = 3;
        assert_eq!(encode_slbc_vk_payload(&ver).err(), Some(SlbcError::Malformed));
        assert_eq!(enc(&|c| c.and_rows[0][0] = word(NW)).err(), Some(SlbcError::Malformed));
        // The first AND row's first term (`w2`, `Id`): its tag and amount bytes.
        let tag_at = SlbcHeader::parse(&good).unwrap().and_off + 12 + 4;
        for (tag, amt) in [(0u8, 1u8), (8, 0), (1, 64), (4, 32), (0x3F, 0), (0x4F, 63), (0x4F, 64), (0x80, 0), (0xFF, 0)] {
            let mut bad = good.clone();
            bad[tag_at] = tag;
            bad[tag_at + 1] = amt;
            let want = if LeanShiftOp::decode(tag, amt).is_some() { None } else { Some(SlbcError::Malformed) };
            assert_eq!(encode_slbc_vk_payload(&bad).err(), want, "op ({tag}, {amt})");
        }
        assert_eq!(enc(&|c| c.pub_words.push(NW)).err(), Some(SlbcError::Malformed));
        assert_eq!(enc(&|c| c.reads[0].vals.push(word(0))).err(), Some(SlbcError::Malformed));
        assert_eq!(enc(&|c| c.reads[0].table = 2).err(), Some(SlbcError::Malformed));
        assert_eq!(enc(&|c| c.blocks[0].and_rows[0][0] = word(8)).err(), Some(SlbcError::Malformed));
        assert_eq!(enc(&|c| c.blocks[0].refs[0] = Affine(NW - 1, B1_STRIDE)).err(), Some(SlbcError::Malformed));
        assert_eq!(enc(&|c| c.tables[1] = Tab::Witness { addr_bits: 3, tuple: 1, off: NW - 4 }).err(), Some(SlbcError::Malformed));
        assert_eq!(
            enc(&|c| c.tables[0] = Tab::Public { addr_bits: 9, tuple: 1, rows: vec![0; 512] }).err(),
            Some(SlbcError::Unsupported)
        );
        assert_eq!(
            enc(&|c| {
                c.num_words = 4096;
                c.blocks[1] = Blk { count: 2, idx_base: 0, refs: vec![Affine(0, 95)], and_rows: vec![[word(0), word(0), word(0)]], reads: vec![] };
            })
            .err(),
            Some(SlbcError::Unsupported)
        );
        // A v2 header with no blocks is malformed.
        let mut c0 = Slbc { num_words: 2, and_rows: vec![[word(0), word(1), word(1)]], ..Default::default() };
        let mut v2 = c0.encode();
        v2[4] = 2;
        v2.splice(32..32, 0u32.to_le_bytes());
        assert_eq!(encode_slbc_vk_payload(&v2).err(), Some(SlbcError::Malformed));
        c0.pub_words = vec![0; MAX_SLBC_PUB + 1];
        assert_eq!(encode_slbc_vk_payload(&c0.encode()).err(), Some(SlbcError::Unsupported));
    }

    #[test]
    fn lean_wfs_dual_rank_demo_lowers_and_freezes() {
        // Lean-emitted v2 fixture: one 7-instance stride-10 block with an `Index` ref and two
        // reads of a witness-slice table per instance.
        let bytes = include_bytes!("../../dsig-slab/tests/descriptors/wfs_dual_rank_demo.slbc");
        let (payload, digest) = encode_slbc_vk_payload(bytes).expect("Lean fixture lowers");
        let vk = VkView::parse(&payload).expect("and freezes");
        let s = vk.slbc.unwrap();
        assert_eq!((s.hdr.version, s.hdr.n_pub, s.n_blocks), (2, 14, 1));
        assert!(s.row_vars() <= crate::wprg::MAX_ROW_VARS && vk.wprg.word_vars() <= crate::wprg::MAX_WORD_VARS);
        assert_eq!(digest, crate::keccak::host_keccak256(&payload));
        let v1 = include_bytes!("../../dsig-slab/descriptors/blinded_port_buyer_leg.slbc");
        let (p1, _) = encode_slbc_vk_payload(v1).expect("Lean v1 fixture lowers");
        assert_eq!(VkView::parse(&p1).unwrap().n_blocks(), 0);
    }
}

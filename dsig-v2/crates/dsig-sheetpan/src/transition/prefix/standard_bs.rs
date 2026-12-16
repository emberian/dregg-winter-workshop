//! Complete the three BinExtShout reductions in the SFR2 prefix.
//! The recorder wires their starting claims and all transcript cells.
//! The same t_val/read cells and IND_TARGET_WORD feed the mixed target.
use super::standard_unified::{SEGMENT_VARS, Slots};
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::{Layout, SegId};

const BASE: usize = 6000;
pub const IND_TARGET_WORD: usize = 8 * (BASE + 99);
const SLOT_VARS: usize = 9;

pub(super) fn at(slot: usize) -> L {
    frob(slot, 0)
}

pub(super) fn frob(slot: usize, exponent: u16) -> L {
    L::zero().with_term(T::fixed(
        (slot % (1 << SLOT_VARS)) as u32,
        exponent,
        (slot >> SLOT_VARS) as u32,
    ))
}

pub(super) struct Gates<'a> {
    pub(super) row: Region,
    words: &'a mut [u64],
    pub(super) next: usize,
}

impl<'a> Gates<'a> {
    pub(super) fn new(main: SegId, words: &'a mut [u64], next: usize) -> Self {
        // The recorder checks canonical tails throughout this segment.
        let mut row = Region::new(main, SEGMENT_VARS - 9 - SLOT_VARS, SLOT_VARS);
        row.tail_lane_end = 0;
        Self { row, words, next }
    }

    // The same operands fill the witness and define the constraints.
    pub(super) fn assign(&mut self, dst: usize, a: L, b: L, c: L) -> L {
        let eval = |x: &L| Region::eval_lin_words(x, self.words, SLOT_VARS, 0);
        let value = eval(&a) * eval(&b) ^ eval(&c);
        Region::write_slot(self.words, 0, dst, 0, value);
        let out = at(dst);
        self.row.push_mul(0, 1, a, b, c.xor_with(&out));
        out
    }

    pub(super) fn fma(&mut self, a: L, b: L, c: L) -> L {
        let slot = self.next;
        self.next += 1;
        self.assign(slot, a, b, c)
    }
    pub(super) fn mul(&mut self, a: L, b: L) -> L {
        self.fma(a, b, L::zero())
    }

    fn product(&mut self, factors: impl Iterator<Item = L>) -> L {
        factors
            .reduce(|a, b| self.mul(a, b))
            .unwrap_or_else(|| L::constant(E::ONE))
    }

    pub(super) fn eq(&mut self, x: &[usize], y: &[usize]) -> L {
        self.product(
            x.iter()
                .zip(y)
                .map(|(&a, &b)| at(a).xor_with(&at(b)).with_const(E::ONE)),
        )
    }
}

pub fn finish(
    layout: &Layout,
    main: SegId,
    s: &Slots,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    if words.len() != layout.words()
        || layout
            .segments()
            .get(main.0)
            .is_none_or(|seg| seg.vars != SEGMENT_VARS)
        || s.bs_r_k.len() != 14
        || s.bs_tau_i.len() != 10
        || s.bs_r_i.len() != 10
        || s.bs_tau_m.len() != 3
        || s.bs_tau_i2.len() != 10
        || s.bs_zp.len() != 13
        || s.bs_prod_finals.len() != 7
    {
        return Err("SFR2 BinExtShout shape".into());
    }
    let mut g = Gates::new(main, &mut words[layout.word_range(main)], BASE);
    g.row
        .push_mul(0, 1, at(s.bs_t_val), at(s.bs_e_val), at(s.bs_k_final));

    let val_eq = g.eq(&s.bs_tau_i, &s.bs_r_i);
    let products = g.product(s.bs_prod_finals.iter().copied().map(at));
    g.row.push_mul(0, 1, val_eq, products, at(s.bs_prod_final));

    // Seven base-four digits. Sum equality over all three bits then
    // remove the absent digit 111. This also works at Boolean challenges.
    let (z_m, z_i) = s.bs_zp.split_at(3);
    let all = g.eq(&s.bs_tau_m, z_m);
    let absent = g.product(s.bs_tau_m.iter().chain(z_m).copied().map(at));
    let rows = g.eq(&s.bs_tau_i2, z_i);
    let mask = g.mul(all.xor_with(&absent), rows);
    let hot =
        super::lookup::one_hot_poly(s.bs_oh_finals.map(at), at(s.bs_beta), |a, b| g.mul(a, b));
    g.row.push_mul(0, 1, mask, hot, at(s.bs_oh_final));

    // Gamma starts at power zero on the first product and continues
    // through all six one-hot finals. Fuse the additions with Horner rows.
    let mut acc = at(s.bs_oh_finals[5]);
    for &slot in s.bs_prod_finals[1..]
        .iter()
        .chain(&s.bs_oh_finals[..5])
        .rev()
    {
        acc = g.fma(at(s.bs_gamma_ind), acc, at(slot));
    }
    g.assign(
        IND_TARGET_WORD / 8,
        at(s.bs_gamma_ind),
        acc,
        at(s.bs_prod_finals[0]),
    );
    assert!(g.next <= IND_TARGET_WORD / 8);
    spec.binext_regions.push(g.row);
    Ok(())
}

#[test]
fn masked_digit_and_horner_match_native() {
    use dsig_binfield::{
        BinTranscript,
        poly::{eq_eval, eq_table},
    };
    let layout = Layout::new(&[("main", SEGMENT_VARS)]).unwrap();
    let main = layout.id("main").unwrap();
    let s = Slots {
        bs_tau_i: (1..11).collect(),
        bs_r_i: (11..21).collect(),
        bs_r_k: (21..35).collect(),
        bs_tau_m: (35..38).collect(),
        bs_tau_i2: (38..48).collect(),
        bs_zp: (48..61).collect(),
        bs_e_val: 61,
        bs_t_val: 62,
        bs_beta: 63,
        bs_gamma_ind: 64,
        bs_prod_finals: core::array::from_fn(|i| 65 + i),
        bs_oh_finals: core::array::from_fn(|i| 72 + i),
        bs_k_final: 78,
        bs_prod_final: 79,
        bs_oh_final: 80,
        ..Slots::default()
    };
    let mut t = BinTranscript::new(b"sfr2/bshout/finals");
    let mut words = vec![0; layout.words()];
    let mut digest = None;
    for digit in [None, Some(0), Some(6), Some(7)] {
        let mut v = t.challenge_exts(81);
        if let Some(m) = digit {
            for i in 0..3 {
                let bit = if (m >> i) & 1 == 0 { E::ZERO } else { E::ONE };
                v[35 + i] = bit;
                v[48 + i] = bit;
            }
        }
        v[78] = v[61] * v[62];
        v[79] = v[65..72]
            .iter()
            .fold(eq_eval(&v[1..11], &v[11..21]), |p, &x| p * x);
        let m_dot = eq_table(&v[35..38])
            .into_iter()
            .zip(eq_table(&v[48..51]))
            .take(7)
            .fold(E::ZERO, |a, (x, y)| a ^ (x * y));
        if let Some(m) = digit {
            assert_eq!(m_dot, if m == 7 { E::ZERO } else { E::ONE });
        }
        let beta = v[63];
        let e1 = v[72..76].iter().fold(E::ONE, |p, &x| p ^ x);
        let mut e2 = E::ZERO;
        for i in 72..76 {
            for j in i + 1..76 {
                e2 ^= v[i] * v[j];
            }
        }
        let hot =
            e1 ^ beta * (e2 ^ beta * (v[76] ^ v[73] ^ v[75] ^ beta * (v[77] ^ v[74] ^ v[75])));
        v[80] = m_dot * eq_eval(&v[38..48], &v[51..61]) * hot;
        let mut target = E::ZERO;
        let mut gp = E::ONE;
        for &x in &v[65..78] {
            target ^= gp * x;
            gp *= v[64];
        }
        for (i, x) in v.into_iter().enumerate() {
            Region::write_slot(&mut words, 0, i, 0, x);
        }
        let mut spec = crate::transition::join::wrap::opening::empty();
        finish(&layout, main, &s, &mut words, &mut spec).unwrap();
        spec.validate(&layout).unwrap();
        let current = spec.spec_digest();
        assert_eq!(*digest.get_or_insert(current), current);
        let reg = &spec.binext_regions[0];
        reg.check_witness(&words).unwrap();
        assert_eq!(Region::read_slot(&words, 0, IND_TARGET_WORD / 8, 0), target);
        for slot in [78, 79, 80, IND_TARGET_WORD / 8, BASE] {
            words[slot * 8] ^= 1;
            assert!(reg.check_witness(&words).is_err());
            words[slot * 8] ^= 1;
        }
    }
}

//! Complete the three BinExtShout reductions in the SFR2 prefix.
//! The recorder wires their starting claims and all transcript cells.
//! The same t_val/read cells and IND_TARGET_WORD feed the mixed target.
//!
//! The rows are `Dsig.Sheetpan.Bs.template`, loaded from
//! `descriptors/bs.spg`. `Dsig.Sheetpan.BsSound.finals` states that on
//! every satisfying table `k_final = t_val * e_val`,
//! `prod_final = eq(tau_i, r_i) * Π prod_finals`,
//! `oh_final = (eq(tau_m, z_m) + Π tau_m Π z_m) * eq(tau_i2, z_i) * hot`, and
//! the indicator target is `Σ_k gamma^k x_k` over the seven product and six
//! one-hot finals. `Dsig.Sheetpan.BsSound.verifies` states that with the
//! transcript recorded where the parameters point and the round chains
//! reducing to the final cells, the Lean model of `verify`
//! (`Dsig.Spine.BinExtShout.verify`) accepts and returns the obligation
//! those cells hold.
use super::standard_unified::{SEGMENT_VARS, Slots};
use crate::lean_piece::{BS, Template, consts};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId};
use std::sync::OnceLock;

pub const IND_TARGET_WORD: usize = 8 * consts::BS_IND_TARGET_SLOT;

/// The parameter words of `Dsig.Sheetpan.Bs.template`.
fn params(s: &Slots) -> Vec<u64> {
    let mut ps = vec![
        s.bs_t_val,
        s.bs_e_val,
        s.bs_k_final,
        s.bs_prod_final,
        s.bs_oh_final,
        s.bs_beta,
        s.bs_gamma_ind,
    ];
    ps.extend(s.bs_prod_finals);
    ps.extend(s.bs_oh_finals);
    for cells in [&s.bs_tau_i, &s.bs_r_i, &s.bs_tau_m, &s.bs_tau_i2, &s.bs_zp] {
        ps.extend(cells.iter().copied());
    }
    ps.into_iter().map(|x| x as u64).collect()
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
    static TEMPLATE: OnceLock<Result<Template, String>> = OnceLock::new();
    TEMPLATE
        .get_or_init(|| Template::decode(BS))
        .as_ref()
        .map_err(Clone::clone)?
        .piece(&params(s))?
        .install(layout, &[main], words, spec)
}

#[test]
fn masked_digit_and_horner_match_native() {
    use crate::structured::RowBinExtRegion as Region;
    use dsig_binfield::{
        BinExt as E, BinTranscript,
        poly::{eq_eval, eq_table},
    };
    /// First scratch slot of the template, `Dsig.Sheetpan.Bs.base`.
    const BASE: usize = 6000;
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

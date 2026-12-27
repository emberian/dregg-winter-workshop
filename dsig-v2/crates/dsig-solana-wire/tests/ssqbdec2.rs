// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check Lean's full tables and their row-to-column layout independently
//! of proof generation, including the tables used by the large benchmarks.
use dsig_solana_wire::field::Ext3 as E;
use dsig_solana_wire::ssqbdec2::{Error, Frame, WiredCircuit, WiredConfig, decode_rows};

#[path = "ssqbdec2/fixture.rs"]
mod fixture;
use fixture::Fixture;

#[test]
fn lean_rows_bind_the_private_input_and_all_reads() {
    for k in [10, 11, 14, 17, 18] {
        let f = Fixture::load(k);
        let c = &f.circuit;
        let frame: Frame = core::array::from_fn(|i| (i * 37 + k as usize) as u8);
        let mut advice = f.honest_advice(&frame);
        let v = c.eval_witness(&frame, &advice).unwrap();
        c.check_witness(&frame, &v).unwrap();
        advice.pop();
        let missing = c.eval_witness(&frame, &advice).unwrap();
        assert_eq!(c.check_witness(&frame, &missing), Err(Error::Gate(f.secret_wire as usize + 1)));
        let mut seen = vec![false; v.len()];
        for &p in &c.sigma {
            assert!(!core::mem::replace(&mut seen[p as usize], true));
        }
    }
}

#[test]
fn lean_table_layout_and_rejections() {
    let bytes = include_bytes!("../artifacts/ssqbdec2/k10.rows");
    let f = Fixture::read(bytes).unwrap();
    let n = f.circuit.cfg.num_rows();
    let start = 8 + 16 + 66 * 4;
    let rows = decode_rows(&bytes[start..]).unwrap();
    let mut last: Vec<usize> = (0..n).collect();
    for (r, (reads, selectors)) in rows.iter().enumerate() {
        for (j, &a) in reads.iter().enumerate() {
            let site = (j + 1) * n + r;
            assert_eq!(f.circuit.sigma[last[a as usize]] as usize, site);
            last[a as usize] = site;
        }
        for (j, &s) in selectors.iter().enumerate() {
            assert_eq!(f.circuit.s_gate[j * n + r], s);
        }
    }
    for (w, &site) in last.iter().enumerate() {
        assert_eq!(f.circuit.sigma[site] as usize, w);
    }
    for end in [0, 8, start - 1, bytes.len() - 108, bytes.len() - 1] {
        assert!(matches!(Fixture::read(&bytes[..end]), Err(Error::Layout)));
    }
    for (slot, w) in [(0, f.digest_wire), (0, f.bit_wires[1]), (65, 0), (65, f.secret_wire - 1)] {
        let mut bad = bytes.to_vec();
        let pos = 8 + 16 + 4 * slot;
        bad[pos..pos + 4].copy_from_slice(&w.to_le_bytes());
        assert!(matches!(Fixture::read(&bad), Err(Error::Layout)));
    }
    let mut bad = bytes.to_vec();
    bad[start..start + 4].copy_from_slice(&(n as u32).to_le_bytes());
    assert!(matches!(Fixture::read(&bad), Err(Error::Wiring(p)) if p == n));
    bad[8..12].copy_from_slice(&2u32.to_le_bytes());
    assert!(matches!(Fixture::read(&bad), Err(Error::Config)));
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared by the wire crate and crossing-counter-sbf. Only witness data
//! depends on the runtime frame. All rows come from solift/wired-rows.
extern crate std;

use super::{Error, Frame, WiredCircuit, WiredConfig, decode_rows};
use self::std::vec::Vec;
use super::E;

pub struct Fixture {
    pub circuit: WiredCircuit,
    pub bit_wires: [u32; 64],
    pub digest_wire: u32,
    pub secret_wire: u32,
    target: E,
}

impl Fixture {
    pub fn read(bytes: &[u8]) -> Result<Self, Error> {
        let rest = bytes.strip_prefix(b"SSQROWS1").ok_or(Error::Layout)?;
        let cfg = WiredConfig::from_bytes(rest).ok_or(Error::Layout)?;
        if !cfg.ok() {
            return Err(Error::Config);
        }
        let (meta, table) = rest[16..].split_at_checked(66 * 4).ok_or(Error::Layout)?;
        let wire = |i: usize| u32::from_le_bytes(meta[4 * i..4 * i + 4].try_into().unwrap());
        let bit_wires = core::array::from_fn(wire);
        let digest_wire = wire(64);
        let secret_wire = wire(65);
        let rows = decode_rows(table)?;
        let circuit = WiredCircuit::from_rows(cfg, &rows)?;
        if bit_wires.into_iter().chain([digest_wire, secret_wire]).any(|w| w as usize >= rows.len()) {
            return Err(Error::Layout);
        }
        let mut inputs = bit_wires.to_vec();
        inputs.push(secret_wire);
        inputs.sort_unstable();
        if inputs.windows(2).any(|p| p[0] == p[1])
            || inputs.iter().any(|&w| w < 32 || rows[w as usize].1[1] != E::ZERO)
            || rows[digest_wire as usize].1[1] != E::ONE
        {
            return Err(Error::Layout);
        }
        let (reads, selectors) = rows.get(secret_wire as usize + 1).ok_or(Error::Layout)?;
        if reads[..2] != [secret_wire, digest_wire] || selectors[1] != E::ZERO || selectors[0] == E::ZERO {
            return Err(Error::Layout);
        }
        let target = selectors[0];
        Ok(Self { circuit, bit_wires, digest_wire, secret_wire, target })
    }

    pub fn load(k: u32) -> Self {
        let bytes = match k {
            10 => &include_bytes!("../../artifacts/ssqbdec2/k10.rows")[..],
            11 => &include_bytes!("../../artifacts/ssqbdec2/k11.rows")[..],
            // Keep the large benchmark tables out of every test binary.
            _ => &std::fs::read(std::format!(
                "{}/../dsig-solana-wire/artifacts/ssqbdec2/k{k}.rows", env!("CARGO_MANIFEST_DIR")
            )).expect("run scripts/emit-all solift/wired-rows"),
        };
        let fixture = Self::read(bytes).unwrap();
        assert_eq!(fixture.circuit.cfg, WiredConfig::for_k(k));
        fixture
    }

    pub fn honest_advice(&self, frame: &Frame) -> Vec<(u32, E)> {
        let word = u64::from_le_bytes(frame[..8].try_into().unwrap());
        let mut advice: Vec<_> = self.bit_wires.iter().enumerate()
            .map(|(i, &w)| (w, E::from_bit(word >> i & 1 != 0))).collect();
        let v = self.circuit.eval_witness(frame, &advice).unwrap();
        let digest = v[self.digest_wire as usize];
        advice.push((self.secret_wire, self.target * digest.inverse()));
        advice
    }
}

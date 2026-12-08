// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Where a custodian's correlations come from.
//!
//! Every product of the 3-custodian engine consumes a correlation (masked inputs and their product, with MAC
//! shares) and every spline gate a masked `DPF` key pair. There are two sources.
//!
//! - [`Correlations::Dealt`]: the call's rotating dealer `d` generates both and sends its evaluators the
//!   correction words. `d` knows every mask it deals.
//! - [`Correlations::DealerFree`]: no custodian knows any mask. Product correlations come from the replicated
//!   pair-seed generator of `dark_3pc_core` (`mpc::pcgcorr`): each mask is the sum of three pseudorandom
//!   components, each held by two custodians, on both residue planes (`p61` and `m61`), and every product is
//!   sacrificed. Spline keys come from [`dark_nonlin::dpf_dkg3`]: the two evaluators generate them jointly, the
//!   third custodian supplies commodity randomness and is checked, in a preprocessing phase that runs before the
//!   input exists ([`Correlations::preprocess_block`]).
//!
//! Both sources serve the same threat model (three custodians, at most one corrupt, abort on deviation). The
//! masks differ between the two, because they are drawn from different randomness; what must agree, and what the
//! test below checks on fixed seeds, is every opened gate output.
//!
//! The matrix-triple generator of [`dark_nonlin::matpcg`] is not a source here: its `Gen` is a trusted dealer.

use crate::layer::{spline_schedule_tree, Ancestry, Plan};
use dark_3pc_core::mpc::Party;

/// Source of a custodian's product and spline correlations.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Correlations {
    #[default]
    Dealt,
    DealerFree,
}

impl Correlations {
    /// Put `p` in this mode. Call before the first gate: all three custodians must agree on the mode from the
    /// first call on. Dealer-free cannot be combined with the dual truncation (`Party::trunc_dual`), whose mask and
    /// floors are dealt by one custodian.
    pub fn arm(self, p: &mut Party) -> Result<(), &'static str> {
        if self == Self::DealerFree && p.trunc_dual {
            return Err("dealer-free correlations cannot be combined with the dual truncation, which deals its mask");
        }
        p.dealer_free = self == Self::DealerFree;
        Ok(())
    }

    /// Offline phase of one GDN block over the token forest `anc`: under [`Correlations::DealerFree`], generate the
    /// spline correlations of every spline call the block will make, in schedule order. Nothing to do when dealt.
    /// `p` must have been armed with the same mode.
    pub fn preprocess_block(self, p: &mut Party, plan: &Plan, anc: &Ancestry) {
        assert_eq!(p.dealer_free, self == Self::DealerFree, "custodian {}: armed with another correlation source", p.id);
        if self == Self::DealerFree {
            p.preprocess_splines(&spline_schedule_tree(plan, anc));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_3pc_core::net::Mesh;
    use dark_nonlin::field61::{fp61_mul, fp61_sub, P61};

    const XS: [u64; 5] = [0, 1, 4_242_424_242, P61 - 1, 1 << 40];
    const YS: [u64; 5] = [7, P61 - 3, 99, P61 - 1, 1 << 30];

    /// Additive shares of `xs`: custodian 0 holds `x - pad`, custodian 1 the pad, custodian 2 zero.
    fn share3(id: usize, xs: &[u64]) -> Vec<u64> {
        xs.iter()
            .enumerate()
            .map(|(i, &x)| match id {
                0 => fp61_sub(x, 1000 + i as u64),
                1 => 1000 + i as u64,
                _ => 0,
            })
            .collect()
    }

    /// Three custodians on threads; each authenticates its shares of `XS` and `YS`, multiplies them elementwise and
    /// opens the product to custodians 0 and 1, with every MAC and sacrifice check flushed. Returns what those two
    /// opened, and whether custodian 2 (who must learn nothing) opened anything.
    fn opened_products(mode: Correlations) -> (Vec<u64>, Vec<u64>, bool) {
        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let hs: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] =
                        std::array::from_fn(|j| if j == id { [0u8; 32] } else { [(id.min(j) * 7 + id.max(j)) as u8 + 41; 32] });
                    let mut p = Party::new(mesh, pair, [id as u8 + 61; 32]);
                    mode.arm(&mut p).expect("no dual truncation");
                    let x = p.auth3(&share3(id, &XS));
                    let y = p.auth3(&share3(id, &YS));
                    let z = p.mul(&x, &y);
                    let held = p.to_pair(&z, 2);
                    let opened = p.open_pair(2, &held, "test/reveal");
                    p.flush();
                    opened
                })
            })
            .collect();
        let mut out: Vec<Vec<u64>> = hs.into_iter().map(|h| h.join().expect("honest run passes every check")).collect();
        let at2 = out.pop().unwrap();
        let at1 = out.pop().unwrap();
        let at0 = out.pop().unwrap();
        (at0, at1, !at2.is_empty())
    }

    /// The dealer-free source drives the product gate to the same opened values as the dealt source, and both
    /// equal the cleartext products. Control: the expected vector is not all equal, and includes wrap-around
    /// (`(p - 1)^2 = 1`).
    #[test]
    fn dealer_free_products_open_to_the_dealt_products() {
        let want: Vec<u64> = XS.iter().zip(&YS).map(|(&x, &y)| fp61_mul(x, y)).collect();
        assert_eq!(want[3], 1);
        assert_ne!(want[0], want[2]);
        let dealt = opened_products(Correlations::Dealt);
        let free = opened_products(Correlations::DealerFree);
        for (name, (at0, at1, leaked)) in [("dealt", &dealt), ("dealer-free", &free)] {
            assert_eq!(at0, &want, "{name}: custodian 0");
            assert_eq!(at1, &want, "{name}: custodian 1");
            assert!(!leaked, "{name}: custodian 2 must not see the opening");
        }
    }

    #[test]
    fn dealer_free_refuses_the_dealt_dual_truncation() {
        let (mut meshes, _clients) = Mesh::local_three().expect("local_three");
        let mut p = Party::new(meshes.remove(0), [[0; 32], [42; 32], [43; 32]], [9; 32]);
        p.trunc_dual = true;
        assert!(Correlations::DealerFree.arm(&mut p).is_err());
        assert!(!p.dealer_free);
        assert!(Correlations::Dealt.arm(&mut p).is_ok());
    }
}

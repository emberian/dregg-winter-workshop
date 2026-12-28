// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public paths for the semantic VM and SolanaSquared applications.
#![deny(warnings)]

pub use panzk_vm::*;

#[cfg(feature = "full")]
pub use panzk_contracts::agile_verifier;
#[cfg(feature = "full")]
pub mod solana_squared;
#[cfg(feature = "full")]
pub mod sbpf_instructions;
#[cfg(feature = "full")]
pub mod transparent320;
#[cfg(feature = "full")]
pub mod mldsa_book;

#[cfg(test)]
pub mod sem_vm {
    pub use panzk_vm::sem_vm::*;
    mod tests {
        /// What the cuts make of the tables of the rooms L1 checks proofs in: each room's table under
        /// its exact counts and as it is laid out, with the pieces of both
        /// ([`Layout::tiling_shape`]). No proof is made.
        #[test]
        #[ignore = "a survey; prints"]
        fn what_the_cuts_make_of_l1s_rooms() {
            use crate::solana_squared::step::{l1, step_book};
            for (name, room) in &l1::ROOMS {
                step_book().print_room_cuts(name, &room.counts().unwrap());
            }
        }
    }
}

#[cfg(all(test, feature = "cap-fold"))]
pub mod uniform_blind_vc {
    pub use panzk_vm::uniform_blind_vc::*;
    mod tests {
        use super::*;
        use crate::tab::TabSigner;

        // This cross-crate case uses only a subset of the shared fixture.
        #[allow(dead_code)]
        mod fixture {
            use super::*;
            include!("../../panzk-vm/src/uniform_blind_vc/fixture.rs");
            pub(super) fn check() {
                use crate::solana_squared::step::last_wire::hiding::assert_child;
                let fx = setup_fixture();
                let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
                let binding = [0x36; 32];
                let (st, p) = fx.circuit.prove_machine_slab(&wit, &fx.registry, &binding, [9; 32]).unwrap();
                let context = UniformBlindVcCircuit::machine_context(&binding);
                assert_child("credential", fx.circuit.circuit(), &st.pub_io(), &context, &p);
            }
        }

        #[test]
        fn hiding_machine_credential() {
            fixture::check()
        }
    }
}

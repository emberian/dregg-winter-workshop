// SPDX-License-Identifier: AGPL-3.0-or-later
//! The certificate of a treasury's circuit as L1 checks it (Lean `SolanaSquaredBook/L1Vault`).
//!
//! What admits a circuit for a floor is a run of the `.zolean` book, which accepts a kernel proof of the Lean statement about the two
//! ([`super::super::vault`]). The registry of a receiver off chain checks it by a hiding proof of that run. For L1 the same run is proved
//! as a batch is ([`super::l1`]): transparently, in one room, so that one key checks every certificate, and L1 checks
//! it call by call. Then it writes down the statement about the floor and the circuit it is given, and compares
//! ([`dsig_solana_wire::claim_run::admitted`]).
//!
//! A proof for L1 hides nothing it opens of the run. Whoever wants the Lean proof kept to themselves settles in a vault without a
//! [`Checker`](super::super::vault::Checker), whose committee takes the hiding certificate.

use super::StepError;
use super::l1::{L1Proof, Opening1, shape_files_of_run};
use crate::sem_vm::SemTileCounts;
use crate::zolean::{HolographicEnv, ZoleanWitness, zklean_semvm_program};

/// The room's name: where its shape and its programs are, beside the batches'.
pub const ROOM: &str = "floor";

/// How many lanes each region of the `.zolean` book has in a certificate, how many words its memory and how many blocks its sponge.
/// Regions a closed theorem of the interface does not use have none: imports, multiplication, upgrades by reflection, and new inductive
/// types. The statement of four payments (`split_admitted`) takes 89 of a hundred lanes of the largest.
pub fn room() -> SemTileCounts {
    let mut activations = vec![1, 1 << 10, 1 << 7, 0, 1 << 16, 1 << 8, 1 << 8, 1 << 14, 1 << 12, 1 << 13, 1 << 15, 1 << 12, 1 << 17, 1 << 16];
    activations.resize(zklean_semvm_program().regions().len(), 0);
    SemTileCounts { activations, arena_words: 1 << 21, hash_ops: 1 << 15 }
}

/// Prove for L1 that the kernel accepts the proof in `wit`, of whatever statement its goal is, in the environment `env`.
pub fn prove(env: &HolographicEnv, wit: &ZoleanWitness, opening: Opening1, entropy: [u8; 32]) -> Result<L1Proof, String> {
    let (exec, _) = wit.execute(env).map_err(|e| format!("{e:?}"))?;
    L1Proof::of(zklean_semvm_program(), exec, opening, &room(), entropy).map_err(|e| format!("{e:?}"))
}

/// What `ssq-l1-emit` reads of the room, from any certificate in it.
pub fn shape_files(env: &HolographicEnv, wit: &ZoleanWitness) -> Result<Vec<(&'static str, String)>, StepError> {
    let (exec, _) = wit.execute(env).map_err(|_| StepError::Refused)?;
    shape_files_of_run(zklean_semvm_program(), exec, &room())
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use dsig_solana_wire::vault_floor::{Circuit, Terms};

    use super::super::super::self_upgrade::interface;
    use super::super::super::vault::{FloorInterface, FloorSpec};
    use super::super::l1::form_is;
    use super::*;
    use crate::vk_refine::CircuitDesc;
    use crate::zklean::{ZkLeanTables, parse_zlpub};

    fn artifacts() -> PathBuf {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts").into()
    }

    fn read(name: &str) -> String {
        std::fs::read_to_string(artifacts().join(name)).unwrap_or_else(|e| panic!("{name}: {e} (scripts/emit-all panzk/zklean-vaultfloor)"))
    }

    fn statement(face: &FloorInterface, stem: &str) -> (FloorSpec, CircuitDesc, ZoleanWitness) {
        let (floor, circuit) = face.claim_of_statement(&parse_zlpub(&read(&format!("{stem}.zlpub"))).unwrap()).unwrap();
        let tables = ZkLeanTables::parse(&read(&format!("{stem}.zlwit"))).unwrap();
        (floor, circuit, ZoleanWitness::from_zlwit_in_env(&tables, face.env(), &Default::default()).unwrap())
    }

    fn terms(face: &FloorInterface, floor: &FloorSpec, circuit: &Circuit) -> Terms {
        let mut t = Terms::EMPTY;
        t.begin(&face.checker(&[0; 32]));
        Terms::first(floor.unit, floor.count, circuit).into_iter().for_each(|n| t.make(n));
        t
    }

    /// The roots L1 makes of a floor and a circuit are those of the run that accepts the statement about them, and of no other of the
    /// statements: another circuit, another floor, another environment.
    #[test]
    fn l1_writes_the_statement() {
        let face = interface(&artifacts()).unwrap();
        let checker = face.checker(&[0; 32]);
        let roots = |floor: &FloorSpec, circuit: &CircuitDesc| {
            let code = circuit.code();
            let c = Circuit::read(&code).unwrap();
            assert_eq!(c.digest(), circuit.digest());
            checker.roots(&mut terms(&face, floor, &c), floor.unit, floor.count, &c).unwrap()
        };
        let mut of = Vec::new();
        for stem in ["zklean_vaultfloor_fixed", "zklean_vaultfloor_split", "zklean_vaultfloor_over", "zklean_vaultfloor_wide"] {
            let (floor, circuit, wit) = statement(&face, stem);
            let (exec, goal) = wit.execute(face.env()).unwrap();
            assert_eq!(goal, face.goal(&floor, &circuit).unwrap());
            assert_eq!(checker.floor(floor.unit, floor.count), face.floor_digest(&floor));
            let s = &exec.statement;
            assert_eq!(roots(&floor, &circuit), (s.pre_root, s.settled_root), "{stem}");
            assert!(SemTileCounts::of(&exec).fits(&room()), "{stem}: {:?} in {:?}", SemTileCounts::of(&exec), room());
            of.push((floor, circuit, s.settled_root));
        }
        for (i, a) in of.iter().enumerate() {
            for (j, b) in of.iter().enumerate() {
                assert_eq!(roots(&a.0, &b.1).1 == a.2, i == j || a.1 == b.1);
                assert_eq!(roots(&a.0, &b.1).1 == b.2, i == j || a.0 == b.0);
            }
        }
        // The floor of a thousand lamports is written in one call; that of five billion units needs some of its numbers first.
        let first = |i: usize| Terms::first(of[i].0.unit, of[i].0.count, &Circuit::read(&of[i].1.code()).unwrap()).len();
        assert_eq!([0, 1, 2].map(first), [0; 3]);
        assert!((1..=2).contains(&first(3)));
    }

    /// The proof the emitter reads is of the room's form.
    #[test]
    fn the_form_is_the_rooms() {
        let face = interface(&artifacts()).unwrap();
        let (_, _, wit) = statement(&face, "zklean_vaultfloor_fixed");
        form_is(ROOM, zklean_semvm_program(), &wit.execute(face.env()).unwrap().0, &room());
    }
}

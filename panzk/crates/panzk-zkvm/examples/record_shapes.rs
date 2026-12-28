// SPDX-License-Identifier: AGPL-3.0-or-later
//! `record_shapes ARTIFACTS [q22|fp|static-reads|verifier|legs|general-ladder|general-dealer|general-gauge|orders|rights|fold|keys|root|root-key|l1|last|custody|micro|small]..`: what Lean's emitters of verifiers read of the proofs those verify.
//!
//! A verifier inside a book, or on L1, is emitted for proofs of one shape: where each run's words are in the transcript, the
//! sponge's calls, the opening's numbers. This proves one statement of each shape with fixed seeds, records the native verifier,
//! and writes `header.txt`, `cursors.txt`, `calls.txt`, `shape.txt` and `runs.txt` under `ARTIFACTS/sem_vm/` (the crate's
//! `artifacts` directory, or a staged one):
//!
//! * `q22`: `transparent_q22`, leaf 0 of the registered q22 RAM fixture;
//! * `fp`: `fp_parallel_q22`, the grammars and the source table of the leaves that the registered fixed-point book verifies
//!   (`source.txt`, `grammar0.txt`, `grammar3.txt`);
//! * `static-reads`: `transparent_static_reads`, a child whose adjacent link has a group of several hosts;
//! * `fold`: `verifier/fold` and `verifier/closing`, a fold and a closing in their rooms, as children of others. It reads the rooms' descriptors, `verifier/<room>/verifier.desc`, so it is no default;
//! * `l1`: `solana_squared_l1/<room>`, every room L1 checks proofs in. The room `floor` is recorded from the certificate in
//!   `ARTIFACTS/zklean_vaultfloor*`.
//! * `verifier`: `verifier/<room>`, proofs on the last proof's wire in two rooms, whose descriptors the one verifier reads;
//! * `legs`: `verifier/{cpmm,clmm,orderbook}`, market proofs in their rooms, which the same verifier reads;
//! * `keys`: `verifier/keys.txt`, the hash of the names of the descriptors of a tree of proofs, which the root has as a constant;
//! * `root-clearing`: the public allocation of the three-good account book, before authorizing the transfers;
//! * `orders`: `verifier/orders`, the orders of a transaction on a market;
//! * `rights`: `verifier/rights`, the claims of a transaction that moves bearer rights;
//! * `root`: `solana_squared_l1/root`, a root as L1 checks it: a fold of one proof with its keys in its program. It reads `solana_squared_root.semstate`;
//! * `root-key`: `solana_squared_l1/root/key.words`, the key under which a vault takes such a root. It reads the room's verifier, which is emitted from what `root` writes.
//! * `closing-root` and `closing-root-key`: the same two of `solana_squared_l1/closing`, a closing that L1 checks itself. They read `solana_squared_closing_root.semstate`;
//!
//! * `micro`, `small`: the two smaller custody rooms under `last_proof/<room>`, with the same custody output layout.
//! * `custody`: `last_proof/custody`, the room of the custody vault's batches on the last proof's wire, which `ssq-lastproof-emit <dir> custody` reads.
//!
//! These but `orders`, `rights`, `fold`, `keys`, `root`, `root-key`, `closing-root`, `closing-root-key`, `micro`, `small` and `custody` are the default, and the jobs `panzk/recorded-shapes` (`fp`, `verifier`, `legs`), `-children` (`q22`, `static-reads`) and `-rooms` (`l1`) of `scripts/artifacts.tsv`: a change of the proof format or of a
//! book is followed by the shapes and the programs without anybody recording them. `last` writes the rooms on the last proof's
//! wire (`solana_squared_l1/<room>-last`), which no job emits.

use std::fmt::Debug;
use std::path::Path;
use std::time::Instant;

use panzk_zkvm::solana_squared::fission_child;
use panzk_zkvm::solana_squared::self_upgrade::interface;
use panzk_zkvm::solana_squared::step::{agile_book, closed, closing, contract, fold, l1, l1_floor, last_wire::LastOpening, orders, rights_proof};
use panzk_zkvm::transparent_child::{TransparentChild, q22_leaf_child, static_reads_child};
use panzk_zkvm::verifier_machine::Descriptor;
use panzk_zkvm::zklean::ZkLeanTables;
use panzk_zkvm::zolean::ZoleanWitness;

type Files = Vec<(&'static str, String)>;

/// Any error of the crate, as it prints itself.
struct Failed(String);

impl<E: Debug> From<E> for Failed {
    fn from(e: E) -> Self {
        Failed(format!("{e:?}"))
    }
}

fn child(c: &TransparentChild<'_>) -> Result<Files, Failed> {
    let trace = c.record()?;
    if !trace.replay() {
        return Err(Failed("the recorded streams are not one duplex run".into()));
    }
    Ok(fold::shape_files_of(c)?)
}

fn floor(artifacts: &Path) -> Result<Files, Failed> {
    let face = interface(artifacts)?;
    let tables = ZkLeanTables::parse(&std::fs::read_to_string(artifacts.join("zklean_vaultfloor_fixed.zlwit"))?)?;
    let wit = ZoleanWitness::from_zlwit_in_env(&tables, face.env(), &Default::default())?;
    Ok(l1_floor::shape_files(face.env(), &wit)?)
}

fn run() -> Result<(), Failed> {
    let mut args = std::env::args().skip(1);
    let artifacts = std::path::PathBuf::from(args.next().ok_or("the artifacts directory")?);
    let mut families: Vec<String> = args.collect();
    if families.is_empty() {
        families = ["q22", "fp", "static-reads", "verifier", "legs", "l1"].map(String::from).into();
    }
    let write = |dir: &str, made: &mut dyn FnMut() -> Result<Files, Failed>| -> Result<(), Failed> {
        let now = Instant::now();
        let files = made().map_err(|e| Failed(format!("{dir}: {}", e.0)))?;
        let at = artifacts.join("sem_vm").join(dir);
        std::fs::create_dir_all(&at)?;
        for (name, text) in &files {
            std::fs::write(at.join(name), text)?;
        }
        println!("{dir}: {} files in {:.1?}", files.len(), now.elapsed());
        Ok(())
    };
    let venues = || {
        let book = closed::mosaic::node_book(&artifacts.join("sem_vm/solana_squared_l1"))?;
        write(&format!("solana_squared_l1/{}", closed::mosaic::ROOM), &mut || Ok(closed::mosaic::shape_files(book)?))
    };
    for family in &families {
        match family.as_str() {
            "q22" => write("transparent_q22", &mut || child(&q22_leaf_child()?))?,
            "fp" => write("fp_parallel_q22", &mut || Ok(panzk_zkvm::fixed_point_recursion::registered_leaf_files()?))?,
            "static-reads" => write("transparent_static_reads", &mut || child(&static_reads_child()?))?,
            "fold" => {
                let of = |name: &str| -> Result<Descriptor, Failed> { Ok(Descriptor::from_bytes(&std::fs::read(artifacts.join("sem_vm/verifier").join(name).join("verifier.desc"))?)?) };
                let rooms = [of(fold::ROOMS[0])?, of(fold::ROOMS[1])?];
                write("verifier/fold", &mut || Ok(fold::fold_book().shape_files(rooms.clone())?))?;
                write(&format!("verifier/{}", closing::SHAPE), &mut || Ok(closing::closing_book().shape_files(rooms.clone())?))?;
            }
            "keys" => std::fs::write(artifacts.join("sem_vm/verifier/keys.txt"), fold::Keys::read(&artifacts.join("sem_vm/verifier"))?.digest().map(|w| w.to_string()).join(" ") + "\n")?,
            "sbpf-evidence" => write("verifier/sbpf-evidence", &mut || {
                Ok(panzk_zkvm::solana_squared::step::sbpf_evidence_book::shape_files()?)
            })?,
            "wallet-authority" => write("verifier/wallet-authority", &mut || Ok(panzk_zkvm::solana_squared::wallet_authority_account::shape_files()?))?,
            "lob-personal" => write("verifier/lob-personal", &mut || Ok(panzk_zkvm::solana_squared::fission_lob::personal::shape_files()?))?,
            "lob-shared" => write("verifier/lob-shared", &mut || Ok(panzk_zkvm::solana_squared::fission_lob::shared::shape_files()?))?,
            "agent" => write("verifier/agent", &mut || Ok(panzk_zkvm::solana_squared::agent::book::shape_files()?))?,
            "agent-fulfil" => write("verifier/agent-fulfil", &mut || Ok(panzk_zkvm::solana_squared::agent::fulfil::shape_files()?))?,
            "orders" => write("verifier/orders", &mut || Ok(orders::shape_files()?))?,
            "rights" => write("verifier/rights", &mut || Ok(rights_proof::shape_files()?))?,
            "root" => {
                let sem_vm = artifacts.join("sem_vm");
                let keys = fold::Keys::read(&sem_vm.join("verifier"))?;
                let root = fold::FoldBook::read_root(&sem_vm, &keys)?;
                write(&format!("solana_squared_l1/{}", fold::ROOT), &mut || Ok(root.root_shape_files(&keys)?))?;
            }
            "root-key" => {
                let sem_vm = artifacts.join("sem_vm");
                let keys = fold::Keys::read(&sem_vm.join("verifier"))?;
                let rooms = sem_vm.join("solana_squared_l1");
                let key = fold::FoldBook::read_root(&sem_vm, &keys)?.root_key(&keys, &l1::Programs::read(&rooms, fold::ROOT)?)?;
                std::fs::write(rooms.join(fold::ROOT).join(fold::KEY_FILE), key.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>())?;
            }
            "closing-root" => {
                let sem_vm = artifacts.join("sem_vm");
                let keys = fold::Keys::read(&sem_vm.join("verifier"))?;
                let root = closing::ClosingBook::read_root(&sem_vm, &keys)?;
                write(&format!("solana_squared_l1/{}", closing::root::ROOT), &mut || Ok(root.root_shape_files(&keys)?))?;
            }
            "closing-root-key" => {
                let sem_vm = artifacts.join("sem_vm");
                let keys = fold::Keys::read(&sem_vm.join("verifier"))?;
                let rooms = sem_vm.join("solana_squared_l1");
                let key = closing::ClosingBook::read_root(&sem_vm, &keys)?.root_key(&keys, &l1::Programs::read(&rooms, closing::root::ROOT)?)?;
                std::fs::write(rooms.join(closing::root::ROOT).join(fold::KEY_FILE), key.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>())?;
            }
            "venues" => venues()?,
            "l1" => {
                venues()?;
                for (name, room) in l1::ROOMS {
                    write(&format!("solana_squared_l1/{name}"), &mut || Ok(room.shape_files()?))?;
                }
                for (name, room) in closed::ROOMS {
                    write(&format!("solana_squared_l1/{name}"), &mut || Ok(room.shape_files()?))?;
                }
                write(&format!("solana_squared_l1/{}", l1_floor::ROOM), &mut || floor(&artifacts))?;
            }
            "verifier" => {
                for name in fold::ROOMS {
                    let room = fold::room(name).ok_or("missing fold room")?;
                    write(&format!("verifier/{name}"), &mut || Ok(room.last_wire_files(LastOpening::ROOM)?))?;
                }
            }
            "contract" => {
                for shape in [contract::PLAIN, contract::BETTER] {
                    write(&format!("verifier/{shape}"), &mut || Ok(contract::shape_files(shape, &artifacts)?))?;
                }
            }
            "zolean-agile-shard" => {
                write(&format!("verifier/{}", agile_book::ZOLEAN_SHARD_SHAPE), &mut || {
                    Ok(agile_book::shape_files_zolean_shard(&artifacts)?)
                })?;
            }
            "agile" => {
                for shape in [agile_book::STEP_SHAPE, agile_book::UPGRADE_SHAPE] {
                    write(&format!("verifier/{shape}"), &mut || Ok(agile_book::shape_files(shape, &artifacts)?))?;
                }
            }
            "micro" | "small" => {
                let room = if family == "micro" { closed::custody_room::MICRO } else { closed::custody_room::SMALL };
                write(&format!("last_proof/{family}"), &mut || Ok(room.last_wire_files(LastOpening::ROOM)?))?;
            }
            "custody" => write("last_proof/custody", &mut || Ok(closed::custody_room::ROOM.last_wire_files(LastOpening::ROOM)?))?,
            "root-clearing" => {
                use panzk_zkvm::solana_squared::blind_combinatorial::funded;
                write(&format!("verifier/{}", funded::ROOT_CLEARING), &mut || {
                    funded::report_shape_files(&artifacts.join("private_defi")).map_err(Failed)
                })?;
            }
            "general-ladder" => {
                use panzk_zkvm::solana_squared::venue_circuit::general;
                write(&format!("verifier/{}", general::LADDER_SHAPE), &mut || Ok(general::ladder_shape_files()?))?;
            }
            "general-dealer" => {
                use panzk_zkvm::solana_squared::venue_circuit::general;
                write(&format!("verifier/{}", general::DEALER_SHAPE), &mut || Ok(general::dealer_shape_files()?))?;
            }
            "general-gauge" => {
                use panzk_zkvm::solana_squared::venue_circuit::general;
                write(&format!("verifier/{}", general::GAUGE_SHAPE), &mut || Ok(general::gauge_shape_files()?))?;
            }
            "general-bands" => {
                use panzk_zkvm::solana_squared::venue_circuit::general;
                write(&format!("verifier/{}", general::BANDS_SHAPE), &mut || Ok(general::bands_shape_files()?))?;
            }
            "general-margin" => {
                use panzk_zkvm::solana_squared::venue_circuit::general;
                write(&format!("verifier/{}", general::MARGIN_SHAPE), &mut || Ok(general::margin_shape_files()?))?;
            }
            "general-margin-vault" => {
                use panzk_zkvm::solana_squared::venue_circuit::general::margin_plan;
                write(&format!("verifier/{}", margin_plan::SHAPE), &mut || Ok(margin_plan::shape_files()?))?;
            }
            "general-margin-vault-strided" => {
                use panzk_zkvm::solana_squared::venue_circuit::general::margin_plan;
                write(&format!("verifier/{}", margin_plan::STRIDED_SHAPE), &mut || Ok(margin_plan::strided_shape_files()?))?;
            }
            "general-partition" => {
                use panzk_zkvm::solana_squared::venue_circuit::general::margin_plan;
                write(&format!("verifier/{}", margin_plan::PARTITION_SHAPE), &mut || Ok(margin_plan::partition_shape_files()?))?;
            }
            "legs" => {
                write("verifier/cpmm", &mut || Ok(fission_child::shape_files()?))?;
                for venue in [fission_child::CLMM, fission_child::ORDERBOOK] {
                    write(&format!("verifier/{venue}"), &mut || Ok(fission_child::venue_shape_files(venue)?))?;
                }
            }
            "agent-brain" => {
                use panzk_zkvm::solana_squared::agent::brain_book;
                write(&format!("verifier/{}", brain_book::SHAPE), &mut || {
                    brain_book::shape_files(&artifacts).map_err(Failed)
                })?;
            }
            "last" => {
                for (name, room) in l1::ROOMS.into_iter().filter(|r| ["small", "large"].contains(&r.0)) {
                    write(&format!("solana_squared_l1/{name}-last"), &mut || Ok(room.last_wire_files(LastOpening::ROOM)?))?;
                }
            }
            other => return Err(Failed(format!("no family {other}"))),
        }
    }
    Ok(())
}

fn main() {
    if let Err(Failed(e)) = run() {
        eprintln!("record_shapes: {e}");
        std::process::exit(1);
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Offline recording of one Agile Init and the following Fund under one bound key.
//! Prepare both dependencies with `scripts/emit-all panzk/agile-wrap panzk/verifier-agile`.
//! Pass a new output directory, panzk-verifier-emit and agile-wrap-check.
//! The two recorded descriptors must match. No account or program is installed.

use std::{fs, path::Path, process::Command, time::Instant};

use panzk_ledger::{
    sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi},
    solana_squared::{
        agile::{chain, wallet},
        step::{
            Keys, Moves, Root, ZERO,
            agile_book::{
                AgileLeg, AgileMove, AgileTerms, STEP_SHAPE, UPGRADE_SHAPE, ZOLEAN_SHARD_SHAPE,
                ZoleanShardDag, agile_book, compile_agile_shard_witnesses, zolean_shard_room,
            },
            claims::Claim,
            closing::{Place, ProgramCall, ProvenKey, ProvenLeg, descriptor},
            contract::Statement,
            fold::root_room,
            h,
            last_wire::{LastOpening, LastWireProof},
        },
    },
    verifier_machine::Descriptor,
};

const FUEL: u64 = 1 << 32;
const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };
const TAG: Root = [0x53535141474c5731, 0, 0, 0];

fn terms([step, upgrade]: [Root; 2], args: Root) -> Root {
    h(h(TAG, h(step, upgrade)), args)
}

// One inner proof per invocation. The upgrade reaches the componentwise maxima.
// Twelve input words precede the block. The result allocates a root and 18 cells.
fn wrap_room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![1, 24_313, 2_901, 4_212, 21, 30_260, 156_405, 3_064, 3, 1],
        arena_words: 12 + 2_000_880 + 40,
        hash_ops: 3,
    }
}

struct Registration {
    book: &'static SemVmProgram,
    inner: [Descriptor; 2],
    names: [Root; 2],
    args: Root,
    asset: u64,
}

struct Leg {
    proof: LastWireProof,
    place: Place,
    before: Root,
    commitment: Root,
    gains: [i64; 2],
}

// The wrapper and the closing each read the digest and all 36 statement
// words from the result record. Include the local return pointer and fuel.
fn check_record(path: &Path, block: &[u64], descriptor: &Descriptor, proof: &LastWireProof, absorbed: &[u64]) {
    let out = 2 * block[9] as usize;
    assert_eq!(2 * block[8] as usize, out + 40);
    assert_eq!(block[out..out + 4], descriptor.digest());
    let mut statement: Vec<_> = block[out + 4..out + 40].iter().flat_map(|w| w.to_le_bytes()).collect();
    assert_eq!(statement, proof.statement.to_bytes());
    // The native Lean checker reads these 36 VM result words and then the
    // original absorbed stream. The descriptor supplies every offset.
    statement.extend(absorbed.iter().flat_map(|w| w.to_le_bytes()));
    fs::write(path, statement).unwrap();
}

impl Registration {
    fn execute(&self, leg: &Leg, index: usize, path: &Path) -> SemExecution {
        let proof = &leg.proof;
        let s = &proof.statement;
        assert_eq!(proof.program.book_digest(), agile_book().book_digest());
        assert_eq!(proof.program.state_abi(), Some(ABI));
        assert_eq!((s.entry_region, s.arg0, s.arg1, s.fuel_limit), (19, 0, 0, FUEL));
        assert_eq!(s.outcome, SemOutcome::Ok);
        assert_eq!(s.args, self.args);
        assert_eq!(s.pre_root, leg.before);
        assert_eq!(s.settled_root, leg.commitment);
        assert_eq!(s.outs.len(), 17);
        assert_eq!(s.outs[..3], [0, leg.gains[0] as u64, leg.gains[1] as u64]);
        assert_eq!(s.outs[3..], leg.place.outs());
        assert_eq!(s.to_bytes().len(), 36 * 8);

        let bound = terms(self.names, self.args);
        let mut arena = vec![6, 0, 0, 0];
        arena.extend_from_slice(self.names.as_flattened());
        let streams = proof.streams().unwrap();
        let base = self.inner[index].append_main_block(&mut arena, &streams).unwrap();
        assert_eq!(base, 6);
        check_record(path, &arena[12..], &self.inner[index], proof, &streams[0]);
        let call = |m, k: Root| self.book.execute_with_args(9, 0, 0, &k, FUEL, leg.before, m).unwrap();

        // Both names are registered. The streams must only work under the right one.
        let mut crossed = arena[..12].to_vec();
        let other = self.inner[1 - index].append_main_block(&mut crossed, &streams).unwrap();
        assert_eq!(other, 6);
        assert_eq!(call(crossed, bound).statement.outcome, SemOutcome::Trap);
        if index == 0 {
            // Keep the proof intact when testing the pair, including the unused name.
            let mut bad = arena.clone();
            bad[8] ^= 1;
            assert_eq!(call(bad, bound).statement.outcome, SemOutcome::Trap);
            let duplicate = [self.names[0]; 2];
            let mut bad = arena.clone();
            bad[4..12].copy_from_slice(duplicate.as_flattened());
            assert_eq!(call(bad, terms(duplicate, self.args)).statement.outcome, SemOutcome::Trap);
            // Change the verified out record while leaving all proof streams intact.
            let statement = 12 + 2 * arena[12 + 9] as usize + 4;
            for (offset, mask) in [(0, 19 ^ 9), (19 + 16, 1)] {
                let mut bad = arena.clone();
                bad[statement + offset] ^= mask;
                assert_eq!(call(bad, bound).statement.outcome, SemOutcome::Trap);
            }
        }
        let exec = call(arena, bound);
        let out = &exec.statement;
        assert_eq!(out.outcome, SemOutcome::Ok);
        assert_eq!(out.args, bound);
        assert_eq!(out.pre_root, s.pre_root);
        assert_eq!(out.settled_root, s.settled_root);
        assert_eq!(out.outs, s.outs);
        let counts = SemTileCounts::of(&exec);
        println!("inner entry 19, room {index}, statement 36 words, wrapper counts {counts:?}");
        assert!(counts.fits(&wrap_room()));
        exec
    }
}

fn prove_pair(artifacts: &Path, book: &'static SemVmProgram) -> (Registration, [Leg; 2]) {
    let dir = artifacts.join("sem_vm/verifier");
    let shard = descriptor(&dir, ZOLEAN_SHARD_SHAPE).unwrap();
    let inner = [STEP_SHAPE, UPGRADE_SHAPE].map(|name| descriptor(&dir, name).unwrap());
    let names = inner.each_ref().map(Descriptor::digest);
    assert_ne!(names[0], names[1]);
    let (env, witnesses) = compile_agile_shard_witnesses(artifacts, "direct", &[0; 32]).unwrap();
    let terms = AgileTerms {
        identity: wallet(),
        asset1: 1,
        committed: false,
        reward: 1_000_000,
        number: 0,
        statement: Statement::of(&env),
        zolean_shard_shape: shard.digest(),
    };
    let vk = terms.key(names).unwrap().bound_vk();
    println!("inner bound key {vk:016x?}, {} direct shards", witnesses.len());
    let steward = Keys::new([0x61; 32]).vk();
    let (room, opening) = zolean_shard_room();
    let admits = ZoleanShardDag::prove(&env, &witnesses, &room, opening, [1; 32]).unwrap();
    let init = AgileMove::Init { first: chain(), state: vec![ZERO, ZERO, steward], steward, admits };
    let first = Place { tx: [10; 4], nonce: 0, slot: 1, key: [2; 4], inst: [3; 4] };
    let leg = AgileLeg {
        terms: &terms, before: None, action: &init, place: &first, vk, with: None, zolean_desc: Some(&shard),
    };
    assert_eq!(leg.shape(), UPGRADE_SHAPE);
    let (held, gains, proof) = leg.prove([11; 32]).unwrap();
    assert_eq!(gains, [0, 0]);
    let before = held.commitment().unwrap();
    let start = Leg { proof, place: first, before: ZERO, commitment: before, gains };

    let fund = AgileMove::Fund { bounty: 10_000_000 };
    let second = Place { tx: [11; 4], nonce: 1, slot: 2, ..first };
    let leg = AgileLeg {
        terms: &terms, before: Some(&held), action: &fund, place: &second, vk, with: None, zolean_desc: None,
    };
    assert_eq!(leg.shape(), STEP_SHAPE);
    let (after, gains, proof) = leg.prove([12; 32]).unwrap();
    assert_eq!(gains, [10_000_000, 0]);
    let end = Leg { proof, place: second, before, commitment: after.commitment().unwrap(), gains };
    assert_ne!(start.commitment, end.commitment);
    let reg = Registration { book, inner, names, args: terms.hash().unwrap(), asset: terms.asset1 };
    (reg, [start, end])
}

fn record(out: &Path, name: &str, emitter: &Path, proof: &LastWireProof) -> Descriptor {
    let dir = out.join(name);
    fs::create_dir(&dir).unwrap();
    for (file, body) in proof.files().unwrap() {
        fs::write(dir.join(file), body).unwrap();
    }
    assert!(Command::new(emitter).arg("--descriptor").arg(&dir).status().unwrap().success());
    descriptor(out, name).unwrap()
}

fn check_call(path: &Path, vm: &SemVmProgram, leg: &Leg, proven: ProvenLeg, names: [Root; 2], args: Root) {
    let key = &proven.key;
    let bytes = proven.node_bytes().unwrap();
    let call = ProgramCall::from_node_bytes(&bytes).unwrap();
    assert_eq!(call.node_bytes(), bytes);
    assert_eq!(call.shapes().unwrap(), key.shapes);
    assert!(!call.requires_first());
    let place = leg.place;
    let claim = |vk, nonce| Claim::Leg {
        tx: place.tx, key: place.key, commitment: leg.commitment,
        moves: Moves { lamports: leg.gains[0], asset: key.asset, amount: leg.gains[1] },
        before: leg.before, vk, nonce, slot: place.slot,
    };
    let vk = key.bound_vk();
    call.check_node(&place.inst, &claim(vk, place.nonce)).unwrap();
    assert!(call.check_node(&place.inst, &claim(vk, place.nonce + 1)).is_err());
    let mut post = claim(vk, place.nonce);
    let Claim::Leg { commitment, .. } = &mut post else { unreachable!() };
    commitment[0] ^= 1;
    assert!(call.check_node(&place.inst, &post).is_err());
    let mut wrong = key.clone();
    wrong.terms = terms([names[1], names[0]], args);
    assert!(call.check_node(&place.inst, &claim(wrong.bound_vk(), place.nonce)).is_err());
    wrong.terms = args;
    assert!(call.check_node(&place.inst, &claim(wrong.bound_vk(), place.nonce)).is_err());

    // Measure all nine verifier regions, including the descriptor hash and padding blocks.
    let mut cap = root_room();
    cap.activations.truncate(9);
    let streams = proven.proof.streams().unwrap();
    let block = proven.shape.main_block(&streams).unwrap();
    check_record(path, &block, &proven.shape, &proven.proof, &streams[0]);
    let out = block[9];
    let fuel = cap.activations.iter().sum::<usize>() as u64;
    let exec = vm.execute(0, 0, 0, fuel, ZERO, block).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.statement.ret0, out);
    let used = SemTileCounts::of(&exec);
    assert_eq!(used.activations[1], proven.shape.words().len() / 16);
    assert_eq!(used.activations[3], proven.proof.permutations().unwrap().trees());
    assert!(used.fits(&cap));
    println!("nonce {} wire {} of {} bytes, verifier {used:?}", place.nonce, bytes.len(), ProgramCall::MAX_BYTES);
}

fn run(out: &Path, emitter: &Path, checker: &Path) {
    let start = Instant::now();
    let artifacts = Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts");
    let sem = artifacts.join("sem_vm");
    // The ledger embeds its book at compile time. Check it against this recording directory.
    let installed = SemVmProgram::from_lean_state_book_bytes(&fs::read(sem.join("solana_squared_agile.semstate")).unwrap()).unwrap();
    assert_eq!(agile_book().book_digest(), installed.book_digest(), "stale embedded Agile book");
    let bytes = fs::read(sem.join("agile_wrap.semstate")).unwrap();
    let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap()));
    assert_eq!(book.name(), "ssq_agile_wrap_v1");
    assert_eq!(book.state_abi(), Some(ABI));
    println!("wrapper {} bytes digest {:02x?}", bytes.len(), book.book_digest());
    let verifier = SemVmProgram::from_lean_book_bytes(&fs::read(sem.join("verifier/verifier.sembook")).unwrap()).unwrap();
    let (reg, [init, fund]) = prove_pair(&artifacts, book);
    println!("inner pair in {:?}, names {:016x?}, args {:016x?}", start.elapsed(), reg.names, reg.args);

    let mut registered: Option<(Vec<u64>, Root)> = None;
    for (leg, index, name, seed) in [(&init, 1, "init", 21), (&fund, 0, "fund", 22)] {
        let exec = reg.execute(leg, index, &out.join(format!("{name}.inner")));
        let proof = LastWireProof::of(reg.book, exec, LastOpening::ROOM, &wrap_room(), [seed; 32]).unwrap();
        let shape = record(out, name, emitter, &proof);
        let key = ProvenKey { shapes: vec![shape.digest()], terms: terms(reg.names, reg.args), asset: reg.asset };
        if let Some((first, vk)) = &registered {
            assert!(shape.words() == first.as_slice(), "Fund changed the registered descriptor");
            assert_eq!(key.bound_vk(), *vk);
        } else {
            println!("descriptor {} bytes, key {key:016x?}, bound {:016x?}", 8 * shape.words().len(), key.bound_vk());
            registered = Some((shape.words().to_vec(), key.bound_vk()));
        }
        check_call(
            &out.join(format!("{name}.outer")), &verifier, leg, ProvenLeg { key, shape, proof }, reg.names, reg.args,
        );
        println!("{name} complete at {:?}", start.elapsed());
    }
    // Both real recordings must pass the same Lean registration that
    // provides the checked descriptors to the trace consumer.
    assert!(Command::new(checker).arg(sem.join("verifier")).arg(out).status().unwrap().success());
    println!("joint run including registration took {:?}", start.elapsed());
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let out = args.next().expect("record_agile_wrap <new-directory> <panzk-verifier-emit> <agile-wrap-check>");
    let emitter = args.next().expect("path to panzk-verifier-emit");
    let checker = args.next().expect("path to agile-wrap-check");
    fs::create_dir(&out).unwrap();
    run(Path::new(&out), Path::new(&emitter), Path::new(&checker));
}

#[test]
#[ignore = "two real inner and outer proofs, requires the Lean descriptor emitter"]
fn init_and_fund_share_one_bound_key() {
    let emitter = std::env::var_os("SSQ_PROGRAM_EMITTER").expect("path to panzk-verifier-emit");
    let checker = std::env::var_os("SSQ_AGILE_WRAP_CHECK").expect("path to agile-wrap-check");
    let exe = std::env::current_exe().unwrap();
    let dir = exe.parent().unwrap().join(format!("agile-wrap-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    run(&dir, Path::new(&emitter), Path::new(&checker));
    fs::remove_dir_all(dir).unwrap();
}

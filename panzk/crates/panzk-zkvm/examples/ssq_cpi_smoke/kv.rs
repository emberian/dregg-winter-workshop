// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two vault deposits in one signed transaction. The real ELF checks the
//! lock schedule. The private low-byte comparison is a test fixture only.
use super::*;
use panzk_zkvm::solana_squared::step::{
    Keys as Signer,
    closing::cpi::append_vaults,
    span::recursive::mosaic::kv::{Bundle, Guest, Intent, Program, Store, timelock},
};

pub fn vaults(emitter: &Path, dir: &Path, runner: &Path) {
    let emit = |args: &[&str]| assert!(Command::new(emitter).current_dir(dir).args(args).status().unwrap().success());
    let read = |name: &str| fs::read(dir.join(name)).unwrap();
    let book = |name: &str| -> &'static SemVmProgram {
        Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&read(name)).unwrap()))
    };
    let write = |name: &str, files: Vec<(&'static str, String)>| {
        fs::create_dir(dir.join(name)).unwrap();
        for (file, data) in files {
            fs::write(dir.join(name).join(file), data).unwrap();
        }
    };
    let guest = Guest { runner, elf: &dir.join("vault.elf"), key_dir: dir };
    emit(&["--rvcfg-kv-leg", "cfg.key", "cfg.mosvk", "1", "77", "vault.semstate"]);
    let program = Program::new(&read("cfg.key"), &read("cfg.mosvk"), 1, 77, book("vault.semstate")).unwrap();
    let inst = [19; 4];
    let users = [Signer::new([1; 32]), Signer::new([2; 32])];
    let intents = [0, 1].map(|i| Intent {
        caller: [3 + i; 4],
        account: [8 + i; 4],
        asset: 77,
        lamports: 0,
        amount: 31 + i as i64,
        argument: (7 << 32) | 3,
        slots: vec![3],
    });
    let bundle = Bundle::new([17; 4], intents.to_vec()).unwrap();
    let mut store = Store::default();
    store.put([60; 4], 4, [0, 40, 7, 77]).unwrap();
    let funded = |vk, state, tokens| {
        let mut a = account(&vk, &state);
        let Account::Vk(v) = &mut a else { unreachable!() };
        v.port = vec![(0, 0), (77, tokens)];
        a
    };
    let start = |keys: [Root; 2]| {
        let accounts = intents
            .iter()
            .zip(&users)
            .zip(keys)
            .flat_map(|((c, user), key)| {
                [(c.caller, funded(user.vk(), [0; 4], 100)), (c.account, funded(key, store.root(), 40))]
            })
            .collect();
        Batch::new(inst, &Ledger::genesis(accounts, &[]).unwrap())
    };
    // No signing during registration. The state transition binds the
    // account address, instance, transaction, nonce and ledger slot.
    let plan = start([[1; 4]; 2]);
    let traces = [0, 1].map(|i| {
        let prep = bundle.prepare(i, &plan, &store, timelock::apply).unwrap();
        let trace = guest.record(prep, &dir.join(format!("trace{i}"))).unwrap();
        assert_eq!(trace.after().read(intents[i].caller, 3).unwrap(), [0, intents[i].amount as u64, 7, 77]);
        assert_eq!(trace.after().read([60; 4], 4).unwrap(), [0, 40, 7, 77]);
        assert_ne!(trace.after().root(), store.root());
        trace
    });
    let room = SemTileCounts::of(&program.execute(&traces[0]).unwrap());
    println!("vault room {room:?}");
    let first = program.prove(&traces[0], &room, [11; 32]).unwrap();
    first.verify().unwrap();
    write("vault", first.files().unwrap());
    emit(&["--descriptor", "vault"]);
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&fixture(25, true)).unwrap();
    write("policy", hiding::files(&circuit, 32).unwrap());
    emit(&["--hiding", "policy"]);
    emit(&["--cpi-join", "join.semstate"]);
    let contract = Contract {
        book: book("join.semstate"),
        guest: &descriptor(dir, "vault").unwrap(),
        args: program.terms(),
        policy: &descriptor(dir, "policy").unwrap(),
        circuit: &circuit,
        asset: program.asset(),
        route: Route::Manifest,
        before: &[],
        after: &[],
    };
    let effects = [0, 1].map(|i| Effect {
        pre: store.root(),
        post: traces[i].after().root(),
        result: 0,
        moves: Moves { asset: 77, lamports: 0, amount: intents[i].amount },
        place: Place { tx: bundle.tx(), key: intents[i].account, nonce: 0, slot: 0, inst },
    });
    let private = effects.each_ref().map(|e| {
        let mut w = e.public().to_vec();
        w.extend([0x6b511b3bda54f100 | w[10], w[10]]);
        w.resize(128, 0);
        contract.authorize(e, [0; 4], &w).unwrap()
    });
    assert!(contract.execute(&effects[0], [0; 4], &first, &private[1]).is_err());
    let joined = contract.execute(&effects[0], [0; 4], &first, &private[0]).unwrap();
    let fixed = SemTileCounts::of(&joined);
    println!("joined vault room {fixed:?}");
    // With seven final variables the verifier takes 3,882 tree lanes.
    // Move one more variable to the final polynomial to fit the 3,840 lanes.
    let mut opening = FOLD_OPENING;
    opening.shape.final_vars = 8;
    let outer = LastWireProof::of(contract.book, joined, opening, &fixed, [33; 32]).unwrap();
    let trees = outer.permutations().unwrap().trees();
    println!("vault proof needs {trees} tree lanes");
    assert!(trees <= panzk_zkvm::solana_squared::step::fold::root_room().activations[3]);
    write("joined", outer.files().unwrap());
    emit(&["--descriptor", "joined"]);
    let shape = descriptor(dir, "joined").unwrap();
    let key = contract.key(&shape);
    let mut batch = start([key.bound_vk(); 2]);
    let a = ProvenLeg { key, shape: shape.clone(), proof: outer };
    // Measure transport before signing. The full receiver check runs
    // against the actual claims inside the atomic append below.
    let wire = a.node_bytes().unwrap();
    let call = panzk_zkvm::solana_squared::step::closing::ProgramCall::from_node_bytes(&wire).unwrap();
    assert_eq!(wire, call.node_bytes());
    println!("joined vault {} words, {} node bytes", shape.block_words(), wire.len());
    drop((wire, call, first));
    let second = program.prove(&traces[1], &room, [12; 32]).unwrap();
    println!("second guest proved");
    let b = contract.prove_with_opening(&effects[1], [0; 4], &second, &private[1], &fixed, &shape, opening, [34; 32]).unwrap();
    let mut signed: Vec<_> = [a, b]
        .into_iter()
        .enumerate()
        .map(|(i, leg)| {
            let (nonce, request) = bundle.signing_request(i, &batch).unwrap();
            (users[i].sign(nonce, &request).unwrap(), leg)
        })
        .collect();
    let pre = batch.ledger().root();
    assert!(append_vaults(&mut batch, &bundle, &signed[..1]).is_err());
    signed.reverse();
    assert!(append_vaults(&mut batch, &bundle, &signed).is_err());
    signed.reverse();
    signed[1].0.salt ^= 1;
    assert!(append_vaults(&mut batch, &bundle, &signed).is_err());
    signed[1].0.salt ^= 1;
    // Only the second registration is ineligible for transport. Its
    // native proof remains valid. Undo the first admission too.
    let name = signed[1].1.shape.digest();
    signed[1].1.key.shapes.push(name);
    let mut multi = start([signed[0].1.key.bound_vk(), signed[1].1.key.bound_vk()]);
    let old = multi.ledger().root();
    assert!(matches!(
        append_vaults(&mut multi, &bundle, &signed),
        Err(panzk_zkvm::solana_squared::step::StepError::Shape("program registration"))
    ));
    assert_eq!(multi.ledger().root(), old);
    assert!(multi.claims().is_empty());
    signed[1].1.key.shapes.pop();
    assert_eq!(batch.ledger().root(), pre);
    assert!(batch.claims().is_empty());
    let discharges = append_vaults(&mut batch, &bundle, &signed).unwrap();
    let post = batch.ledger().root();
    assert!(append_vaults(&mut batch, &bundle, &signed).is_err());
    assert_eq!(batch.ledger().root(), post);
    assert_eq!(batch.claims().len(), 2);
    for (i, (_, leg)) in signed.iter().enumerate() {
        let bytes = leg.node_bytes().unwrap();
        let c = &intents[i];
        assert_eq!(net(&batch.ledger().get(&c.caller).unwrap().holds(), 77), 100 - i128::from(c.amount));
        assert_eq!(net(&batch.ledger().get(&c.account).unwrap().holds(), 77), 40 + i128::from(c.amount));
        println!("vault {i} verified, {} node bytes", bytes.len());
    }
    if std::env::var_os("SSQ_CPI_CLOSE").is_some() {
        let keys = Keys::read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier")).unwrap();
        let mut n = 70u8;
        let child = batch
            .proving_tape()
            .prove_closed_child("open", &keys, &discharges, || {
                n += 1;
                [n; 32]
            })
            .unwrap();
        assert!(child.claims.is_empty());
        assert_eq!(child.statement().settled_root, post);
        child.holds().unwrap();
        println!("verified the closed vaults with no remaining claims");
    }
}

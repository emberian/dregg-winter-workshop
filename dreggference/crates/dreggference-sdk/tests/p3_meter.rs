//! Local cost experiment only. The combined run uses one staged decision.
//! The program does not derive the draws, authenticate the reference results,
//! close the product argument or authorize any application effect.
use dreggference_sdk::pool_tab::build_zk_tx_v1;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::path::PathBuf;

#[derive(Debug, Default)]
struct Price {
    packets: usize,
    bytes: usize,
    max_bytes: usize,
    cu: u64,
    peak: u64,
}
impl Price {
    fn send(&mut self, vm: &mut LiteSVM, signer: &Keypair, ix: Instruction, ok: bool) {
        self.batch(vm, &[signer], &[ix], ok)
    }
    fn batch(&mut self, vm: &mut LiteSVM, keys: &[&Keypair], ixs: &[Instruction], ok: bool) {
        vm.expire_blockhash();
        let tx = build_zk_tx_v1(
            ixs,
            &keys[0].pubkey(),
            keys,
            vm.latest_blockhash(),
            Some(1_400_000),
        )
        .unwrap();
        let n = tx.message.serialize().len() + 64 * keys.len();
        assert!(n <= 4096);
        let res = vm.send_transaction(tx);
        if !ok {
            let e = res.expect_err("accepted a corrupted fixture");
            assert!(e.meta.compute_units_consumed < 1_400_000);
            return;
        }
        let meta = res.unwrap();
        assert_eq!(meta.fee, 5_000 * keys.len() as u64);
        self.packets += 1;
        self.bytes += n;
        self.max_bytes = self.max_bytes.max(n);
        self.cu += meta.compute_units_consumed;
        self.peak = self.peak.max(meta.compute_units_consumed);
    }
}

#[test]
#[ignore = "P3_METER_SO and a P3_INPUT directory of decision, fold, profile and merkle packets"]
fn price_binary_whir_sections() {
    let path = PathBuf::from(std::env::var_os("P3_INPUT").unwrap());
    let load = |part: &str| std::fs::read(path.join(format!("{part}.bin"))).unwrap();
    let mut vm = LiteSVM::new();
    let payer = Keypair::new();
    let program = Address::new_unique();
    let key = Address::new_unique();
    vm.add_program_from_file(program, std::env::var_os("P3_METER_SO").unwrap())
        .unwrap();
    vm.airdrop(&payer.pubkey(), 2_000_000_000).unwrap();
    let install = |vm: &mut LiteSVM, data: Vec<u8>| {
        vm.set_account(
            key,
            Account {
                lamports: vm.minimum_balance_for_rent_exemption(data.len()),
                data,
                owner: program,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
    };
    let proof = load("decision");
    let mut stage = vec![0; 36 + proof.len()];
    stage[..32].copy_from_slice(payer.pubkey().as_ref());
    install(&mut vm, stage);
    let mut upload = Price::default();
    for (i, bytes) in proof.chunks(3800).enumerate() {
        let mut data = vec![2];
        data.extend_from_slice(&((i * 3800) as u32).to_le_bytes());
        data.extend_from_slice(bytes);
        let ix = Instruction {
            program_id: program,
            accounts: vec![
                AccountMeta::new_readonly(payer.pubkey(), true),
                AccountMeta::new(key, false),
            ],
            data,
        };
        upload.send(&mut vm, &payer, ix, true);
    }
    let acc = vm.get_account(&key).unwrap();
    assert_eq!(&acc.data[36..], proof);
    eprintln!(
        "wire={} rent={} upload={upload:?}",
        proof.len(),
        acc.lamports
    );
    let packet = |data| Instruction {
        program_id: program,
        accounts: vec![AccountMeta::new_readonly(key, false)],
        data,
    };
    let mut merkle = Price::default();
    let mut fold = Price::default();
    let reference = load("fold");
    let profile = load("profile");
    let wide = profile[0] == 8;
    let [n0, n1, n2] = match profile[0] {
        5 => [43usize, 31, 22],
        8 => [27, 22, 17],
        _ => panic!(),
    };
    let draws = 768 + 4 * (n0 + n1 + n2);
    let polynomial = draws + 128 * n0 + 384 * (n1 + n2);
    let mut cursor = draws;
    for (i, (count, width)) in [(n0, 128usize), (n1, 384), (n2, 384)]
        .into_iter()
        .enumerate()
    {
        let rows = load(&format!("merkle{i}"));
        let end = cursor + count * width;
        assert_eq!(&rows[32..32 + count * width], &reference[cursor..end]);
        install(&mut vm, rows.clone());
        let ix = packet(vec![0, i as u8]);
        let m = merkle.cu;
        merkle.send(&mut vm, &payer, ix.clone(), true);
        for off in [0, 32, 32 + count * width, rows.len() - 1] {
            let mut bad = rows.clone();
            bad[off] ^= 1;
            install(&mut vm, bad);
            merkle.send(&mut vm, &payer, ix.clone(), false);
        }
        install(&mut vm, reference.clone());
        let f = fold.cu;
        let ix = packet(vec![1, i as u8, 0, count as u8]);
        fold.send(&mut vm, &payer, ix.clone(), true);
        eprintln!("tree={i} merkle={} fold={}", merkle.cu - m, fold.cu - f);
        let mut corrupt = vec![cursor, 24 * (11 + 6 * i)];
        if i == 2 {
            corrupt.push(polynomial);
        }
        for off in corrupt {
            let mut bad = reference.clone();
            bad[off] ^= 1;
            install(&mut vm, bad);
            fold.send(&mut vm, &payer, ix.clone(), false);
        }
        cursor = end;
    }
    eprintln!(
        "merkle={merkle:?} fold={fold:?} sum_cu={}",
        upload.cu + merkle.cu + fold.cu
    );

    // The oracle supplies coins, draw positions and expected results only.
    // Poison its copies of the rows and final polynomial. Both kernels
    // must use the actual staged wire for those.
    let mut supplied = reference.clone();
    supplied[draws..polynomial + 768].fill(0xa5);
    install(&mut vm, supplied);
    let start = vm.get_balance(&payer.pubkey()).unwrap();
    let scratch = Keypair::new();
    let address = scratch.pubkey();
    let size = 36 + proof.len();
    let create = dreggference_sdk::scan_slash::ix_create_scan_evidence_account(
        &program,
        &payer.pubkey(),
        &address,
        vm.minimum_balance_for_rent_exemption(size),
        size,
    );
    let words = profile[1];
    let check = |a, b| {
        let mut data = vec![3, words, a, b];
        for (i, rows) in [(0, n0 * 132), (1, n1 * 388)] {
            let paths = (load(&format!("merkle{i}")).len() - 32 - rows) / 32;
            data.extend_from_slice(&(paths as u16).to_le_bytes());
        }
        Instruction {
            program_id: program,
            accounts: vec![
                AccountMeta::new_readonly(address, false),
                AccountMeta::new_readonly(key, false),
            ],
            data,
        }
    };
    let pair = vec![
        AccountMeta::new(payer.pubkey(), true),
        AccountMeta::new(address, false),
    ];
    let close = Instruction {
        program_id: program,
        accounts: pair.clone(),
        data: vec![4],
    };
    let mut combined = Price::default();
    let mut offset = 0;
    while offset < proof.len() {
        let mut packet = vec![];
        let mut keys = vec![&payer];
        if offset == 0 {
            packet.push(create.clone());
            keys.push(&scratch);
        }
        let end = (offset + if offset == 0 { 3700 } else { 3800 }).min(proof.len());
        let mut data = vec![2];
        data.extend_from_slice(&(offset as u32).to_le_bytes());
        data.extend_from_slice(&proof[offset..end]);
        packet.push(Instruction {
            program_id: program,
            accounts: pair.clone(),
            data,
        });
        if end == proof.len() {
            packet.push(check(0, if wide { 3 } else { 1 }));
            let mut corrupted = packet.clone();
            *corrupted[0].data.last_mut().unwrap() ^= 1;
            // The last sibling belongs to tree 2, so explicitly test it.
            *corrupted.last_mut().unwrap() = check(2, 3);
            let mut fork = vm.clone();
            combined.batch(&mut fork, &keys, &corrupted, false);
            assert_eq!(vm.get_account(&address), fork.get_account(&address));
            if wide {
                packet.push(close.clone());
            }
        }
        combined.batch(&mut vm, &keys, &packet, true);
        offset = end;
    }
    if !wide {
        assert_eq!(&vm.get_account(&address).unwrap().data[36..], proof);
        combined.batch(&mut vm, &[&payer], &[check(1, 3), close], true);
    }
    assert_eq!(vm.get_balance(&address).unwrap_or_default(), 0);
    let spent = start - vm.get_balance(&payer.pubkey()).unwrap();
    assert_eq!(spent, 5000 * (combined.packets as u64 + 1));
    eprintln!("combined={combined:?} fees={spent}");
}

#[test]
#[ignore = "rate8 P3_METER_SO and a P3_INPUT directory of Exit2 packets and their reference"]
fn price_exit_sections() {
    let path = PathBuf::from(std::env::var_os("P3_INPUT").unwrap());
    let load = |part: &str| std::fs::read(path.join(format!("{part}.bin"))).unwrap();
    let mut vm = LiteSVM::new();
    let payer = Keypair::new();
    let program = Address::new_unique();
    let key = Address::new_unique();
    vm.add_program_from_file(program, std::env::var_os("P3_METER_SO").unwrap())
        .unwrap();
    vm.airdrop(&payer.pubkey(), 2_000_000_000).unwrap();
    let reference = load("reference");
    vm.set_account(
        key,
        Account {
            lamports: vm.minimum_balance_for_rent_exemption(reference.len()),
            data: reference,
            owner: program,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    let profile = load("profile");
    let trees = profile[0];
    assert!(matches!(trees, 2 | 3) && profile.len() == 5);
    let proof = load("decision");
    let scratch = Keypair::new();
    let address = scratch.pubkey();
    let size = 36 + proof.len();
    let rent = vm.minimum_balance_for_rent_exemption(size);
    let create = dreggference_sdk::scan_slash::ix_create_scan_evidence_account(
        &program,
        &payer.pubkey(),
        &address,
        rent,
        size,
    );
    let check = |a, b| Instruction {
        program_id: program,
        accounts: vec![
            AccountMeta::new_readonly(address, false),
            AccountMeta::new_readonly(key, false),
        ],
        data: [&[5, trees, a, b][..], &profile[1..]].concat(),
    };
    let pair = vec![
        AccountMeta::new(payer.pubkey(), true),
        AccountMeta::new(address, false),
    ];
    let close = Instruction {
        program_id: program,
        accounts: pair.clone(),
        data: vec![4],
    };
    let start = vm.get_balance(&payer.pubkey()).unwrap();
    let mut combined = Price::default();
    // Exact end of each path tape in the decision. No extra packets.
    let mut through = if trees == 2 {
        24088 + 45 * 64
    } else {
        20688 + 67 * 64
    };
    let mut boundaries = vec![];
    for count in profile[1..].chunks_exact(2).take(trees as usize - 1) {
        through += 32 * u16::from_le_bytes(count.try_into().unwrap()) as usize;
        boundaries.push(through);
    }
    boundaries.push(proof.len());
    let mut offset = 0usize;
    while offset < proof.len() {
        let end = (offset + if offset == 0 { 3700 } else { 3800 }).min(proof.len());
        let mut ixs = vec![];
        let mut keys = vec![&payer];
        if offset == 0 {
            ixs.push(create.clone());
            keys.push(&scratch);
        }
        ixs.push(Instruction {
            program_id: program,
            accounts: pair.clone(),
            data: [
                &[2][..],
                &(offset as u32).to_le_bytes(),
                &proof[offset..end],
            ]
            .concat(),
        });
        for (i, &boundary) in boundaries.iter().enumerate() {
            if offset < boundary && boundary <= end && boundary < proof.len() {
                let ix = check(i as u8, i as u8 + 1);
                // The same check must fail before this write.
                let mut early = vm.clone();
                Price::default().send(&mut early, &payer, ix.clone(), false);
                ixs.push(ix);
            }
        }
        if end == proof.len() {
            let mut trial = vm.clone();
            let mut diagnostic = Price::default();
            diagnostic.batch(&mut trial, &keys, &ixs, true);
            let staged = trial.get_account(&address).unwrap();
            assert_eq!(&staged.data[36..], proof);
            for i in 0..trees {
                let before = diagnostic.cu;
                diagnostic.send(&mut trial, &payer, check(i, i + 1), true);
                eprintln!("tree={i} cu={}", diagnostic.cu - before);
            }
            let (rows, salts, poly) = if trees == 2 {
                (10264, 24088, 4816)
            } else {
                (9552, 20688, 4920)
            };
            for (at, tree) in [
                (168, 0),
                (rows, 0),
                (salts, 0),
                (poly, trees - 1),
                (proof.len() - 1, trees - 1),
            ] {
                let mut bad = staged.clone();
                bad.data[36 + at] ^= 1;
                trial.set_account(address, bad).unwrap();
                diagnostic.send(&mut trial, &payer, check(tree, tree + 1), false);
            }
            // Coverage control. This meter is intentionally blind to the request.
            let mut changed = staged.clone();
            changed.data[36] ^= 1;
            trial.set_account(address, changed).unwrap();
            for i in 0..trees {
                diagnostic.send(&mut trial, &payer, check(i, i + 1), true);
            }
            // Check the transcript oracle really drives the row fold.
            trial.set_account(address, staged).unwrap();
            let mut oracle = trial.get_account(&key).unwrap();
            oracle.data[11 * 24] ^= 1;
            trial.set_account(key, oracle).unwrap();
            diagnostic.send(&mut trial, &payer, check(0, 1), false);
            // A rejected final check rolls back the same-packet upload.
            let mut rejected = vm.clone();
            let mut corrupt = ixs.clone();
            *corrupt[0].data.last_mut().unwrap() ^= 1;
            corrupt.push(check(trees - 1, trees));
            diagnostic.batch(&mut rejected, &keys, &corrupt, false);
            assert_eq!(rejected.get_account(&address), vm.get_account(&address));
            ixs.push(check(trees - 1, trees));
            ixs.push(close.clone());
        }
        combined.batch(&mut vm, &keys, &ixs, true);
        offset = end;
    }
    assert_eq!(vm.get_balance(&address).unwrap_or_default(), 0);
    let spent = start - vm.get_balance(&payer.pubkey()).unwrap();
    assert_eq!(spent, 5000 * (combined.packets as u64 + 1));
    eprintln!(
        "trees={trees} wire={} rent={rent} combined={combined:?} fees={spent}",
        proof.len()
    );
}

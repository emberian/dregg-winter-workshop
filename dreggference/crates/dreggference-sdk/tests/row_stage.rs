//! Signed v1 JSP2 replay. Only the statement and compressed proof are transmitted.
use dreggference_sdk::pool_tab::{
    build_zk_tx_v1,
    row::{RowStage, Schedule},
};
use dsig_solana_wire::row_stage::*;
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::path::PathBuf;

#[derive(Default, Debug)]
struct Price {
    packets: usize,
    bytes: usize,
    max_bytes: usize,
    cu: u64,
    peak: u64,
}
fn send(vm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], cost: &mut Price) -> u64 {
    vm.expire_blockhash();
    let tx = build_zk_tx_v1(
        ixs,
        &payer.pubkey(),
        &[payer],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let bytes = tx.message.serialize().len() + tx.signatures.len() * 64;
    assert!(bytes <= 4096);
    let meta = vm
        .send_transaction(tx)
        .unwrap_or_else(|e| panic!("packet {} {:?} {:?}", cost.packets, e.err, e.meta.logs));
    let cu = meta.compute_units_consumed;
    cost.packets += 1;
    cost.bytes += bytes;
    cost.max_bytes = cost.max_bytes.max(bytes);
    cost.cu += cu;
    cost.peak = cost.peak.max(cu);
    cu
}
fn reject(vm: &mut LiteSVM, payer: &Keypair, ix: Instruction) {
    vm.expire_blockhash();
    let tx = build_zk_tx_v1(
        &[ix],
        &payer.pubkey(),
        &[payer],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let e = vm.send_transaction(tx).expect_err("unexpected success");
    assert!(
        e.meta.compute_units_consumed < 1_400_000,
        "budget exhaustion"
    );
}
fn replay(var: &str, schedule: Schedule) {
    let dir = PathBuf::from(std::env::var_os(var).expect(var));
    let statement = std::fs::read(dir.join("row-statement.bin")).unwrap();
    let proof = std::fs::read(dir.join("row-proof.bin")).unwrap();
    let verifier = Address::new_unique();
    let writer = Keypair::new();
    let stranger = Keypair::new();
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(verifier, std::env::var("DSIG_SOLANA_SBF_SO").unwrap())
        .unwrap();
    for who in [&writer, &stranger] {
        vm.airdrop(&who.pubkey(), 10_000_000_000).unwrap();
    }
    let stage = RowStage::new(verifier, writer.pubkey(), schedule, &statement).unwrap();
    let packets = stage.packets(&statement, &proof, true).unwrap();
    let uploads = packets.len();
    let mut cost = Price::default();
    let mut phases = [(0, 0u64, 0u64); 6];
    for (i, packet) in packets.iter().enumerate() {
        let cu = send(&mut vm, &writer, packet, &mut cost);
        if i + 1 == uploads {
            phases[REPLAY as usize] = (1, cu, cu)
        }
    }
    let account = vm.get_account(&stage.address).unwrap();
    assert_eq!(account.data.len(), size(STATEMENT + proof.len()).unwrap());
    eprintln!(
        "{var} proof={} stage={} rent={} uploads={cost:?}",
        proof.len(),
        account.data.len(),
        account.lamports
    );
    let mut other = statement.clone();
    other[100] ^= 1;
    let wrong = RowStage::new(verifier, writer.pubkey(), schedule, &other).unwrap();
    assert!(wrong.phase(verifier, &account.data).is_none());
    reject(&mut vm, &writer, packets[1].last().unwrap().clone());
    reject(
        &mut vm,
        &stranger,
        RowStage {
            writer: stranger.pubkey(),
            ..stage
        }
        .close(),
    );
    loop {
        let a = vm.get_account(&stage.address).unwrap();
        let phase = stage.phase(a.owner, &a.data).unwrap();
        if phase == COMPLETE {
            // The consumed proof prefix is the only part of the payload
            // available to the bank. Consumers still need the statement.
            let payload = &a.data[HEADER..HEADER + STATEMENT + proof.len()];
            assert_eq!(&payload[..STATEMENT], &statement);
            let remaining = &payload[STATEMENT..];
            assert_ne!(&remaining[..BANK_OUTPUT], &proof[..BANK_OUTPUT]);
            assert_eq!(&remaining[BANK_OUTPUT..], &proof[BANK_OUTPUT..]);
            break;
        }
        let p = &mut phases[phase as usize];
        let cu = send(&mut vm, &stranger, &[stage.crank(1)], &mut cost);
        eprintln!("phase={phase} step={} cu={cu}", p.0);
        p.0 += 1;
        p.1 += cu;
        p.2 = p.2.max(cu);
        assert!(cost.packets < 512);
    }
    eprintln!("{var} through verification {cost:?}, phases={phases:?}");
    reject(&mut vm, &stranger, stage.crank(1));
    let before = vm.get_balance(&writer.pubkey()).unwrap();
    send(&mut vm, &writer, &[stage.close()], &mut cost);
    assert!(vm.get_account(&stage.address).is_none());
    assert_eq!(
        vm.get_balance(&writer.pubkey()).unwrap(),
        before + account.lamports - 5000
    );
    eprintln!("{var} after reclaim {cost:?}");
}
#[test]
#[ignore = "set ROW_TRANSFER, ROW_WITHDRAW, ROW_STANDARD and DSIG_SOLANA_SBF_SO"]
fn browser_rows() {
    replay("ROW_TRANSFER", Schedule::Everyday80);
    replay("ROW_WITHDRAW", Schedule::Everyday80);
    replay("ROW_STANDARD", Schedule::Standard128);
}

use dreggference_sdk::pool_tab::row::{market::exit_range, RowExitQuote, RowFeeQuote, RowVault};
use dsig_solana_wire::row_vault as v;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn browser(
    mode: &str,
    vault: RowVault,
    history: &[u8],
    dest: Address,
    service_fee: u64,
) -> Vec<u8> {
    let output = std::process::Command::new("node")
        .current_dir(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../web"))
        .args([
            "scripts/solana-rows.mjs",
            mode,
            &hex(&vault.scope()),
            &hex(history),
            &hex(dest.as_ref()),
            match vault.schedule {
                Schedule::Everyday80 => "quarter-everyday",
                Schedule::Standard128 => "quarter",
            },
            &service_fee.to_string(),
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let s = String::from_utf8(output.stdout).unwrap();
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// Reconstruct the public prefix from chain records only, after stage close.
fn history(vm: &LiteSVM, vault: RowVault) -> Vec<u8> {
    let read = |key: &Address| vm.get_account(key).map(|a| (a.owner, a.data));
    assert!(vault
        .history(32, |key| {
            let (owner, mut data) = read(&key)?;
            if key == vault.record(0) {
                data[v::ROOT] ^= 1;
            }
            Some((owner, data))
        })
        .is_none());
    vault.history(32, |key| read(&key)).unwrap()
}

#[test]
#[ignore = "local Chrome with row WASM and DSIG_SOLANA_SBF_SO"]
fn funded_browser_round_trip() {
    funded(Schedule::Everyday80, false)
}

#[test]
#[ignore = "local Chrome with row WASM and DSIG_SOLANA_SBF_SO"]
fn funded_browser_standard128() {
    funded(Schedule::Standard128, false)
}

#[test]
#[ignore = "local Chrome with row WASM and DSIG_SOLANA_SBF_SO"]
fn funded_browser_service_quote() {
    funded(Schedule::Everyday80, true)
}

fn funded(schedule: Schedule, paid: bool) {
    let verifier = Address::new_unique();
    let vault = RowVault {
        verifier,
        genesis: [81; 32],
        schedule,
    };

    let mut vm = LiteSVM::new();
    vm.add_program_from_file(verifier, std::env::var("DSIG_SOLANA_SBF_SO").unwrap())
        .unwrap();
    let maker = Keypair::new();
    let relayer = Keypair::new();
    let recipient = Keypair::new().pubkey();
    let change = Keypair::new().pubkey();
    for who in [maker.pubkey(), relayer.pubkey()] {
        vm.airdrop(&who, 15_000_000_000).unwrap();
    }
    let owner = browser("owners", vault, &[], recipient, 0)
        .try_into()
        .unwrap();
    let mut deposits = Price::default();
    for (i, amount) in [75_000_000, 25_000_000].into_iter().enumerate() {
        send(
            &mut vm,
            &maker,
            &[vault.deposit(maker.pubkey(), i as u64, amount, owner, [(i + 1) as u8; 24])],
            &mut deposits,
        );
    }
    let rent = vm.get_balance(&vault.address()).unwrap() - 100_000_000;
    eprintln!("pool rent={rent}, deposits={deposits:?}");
    let mut prefix = history(&vm, vault);
    let mut sponsored = vm.clone();
    let actors = [Keypair::new(), Keypair::new(), Keypair::new()];
    let quote = paid.then(|| {
        use dreggference_sdk::pool_tab::row::market::{Offer, Request};
        // Three hypothetical price alternatives for this operator pair.
        // Balances are fixture parameters. Production wallets must read
        // them from a confirmed bank and authenticate the offer separately.
        let now = vm.get_sysvar::<solana_clock::Clock>().slot;
        let offer = |total| Offer {
            total,
            capital_bps: 200,
            upload_bps: 600,
            deadline: now + 500,
            reserve: 1_500_000_000,
            writer_float: 10_000_000,
            closer_float: 10_000_000,
        };
        let book = [offer(3_400_000), offer(3_600_000), offer(3_500_000)];
        let queue = dreggference_sdk::pool_tab::row::market::ReadyQueue::<Address>::new(2);
        let request = Request {
            budget: 4_000_000,
            now,
            min_slots: queue.horizon(50, 1, 0).unwrap(),
            rent: 1_250_000_000,
            setup: 5_000,
            per_slot: 0,
            upload: 105_000,
            finish: 3_071_080,
            lost: 145_000,
            sweep: 5_000,
            wins: 10,
            races: 9,
            expiries: 1,
        };
        let winner = request.choose(&book).unwrap();
        assert_eq!(winner, 2);
        assert_eq!(
            Request {
                wins: 9,
                races: 10,
                ..request
            }
            .choose(&book),
            Some(1)
        );
        assert!(Request {
            min_slots: 500,
            ..request
        }
        .choose(&book)
        .is_none());
        let q = book[winner];
        RowFeeQuote {
            total: q.total,
            capital_bps: q.capital_bps,
            upload_bps: q.upload_bps,
            sponsor: actors[0].pubkey(),
            writer: actors[1].pubkey(),
        }
    });
    // Named service operators have existing fee accounts on both forks.
    // The small individual shares cannot create new rent-exempt accounts.
    if let Some(q) = quote {
        for key in [q.sponsor, q.writer] {
            vm.airdrop(&key, 10_000_000).unwrap();
        }
    }
    let fee = quote.map_or(0, |q| q.total);
    let target = quote.map_or(recipient, |q| q.destination(verifier).unwrap());
    for (mode, to, known, next, remaining) in [
        (
            if paid { "paid" } else { "transfer" },
            target,
            1,
            2,
            100_000_000 - fee,
        ),
        ("recipient", recipient, 2, 5, 30_000_000 - fee),
        (if paid { "paid-change" } else { "change" }, change, 2, 8, 0),
    ] {
        // Both independent spenders can use the same published five-leaf
        // prefix, even after the first withdrawal advances the root.
        let bytes = browser(mode, vault, &prefix, to, fee);
        let statement = v::statement(
            bytes[..352].try_into().unwrap(),
            bytes[352..384].try_into().unwrap(),
        );
        let proof = &bytes[384..];
        let leased = leased_branch(
            &mut sponsored,
            &actors,
            vault,
            &statement,
            proof,
            known,
            next,
            quote.filter(|_| next == 2),
        );
        let payer = relayer.pubkey();
        let stage = RowStage::new(verifier, payer, vault.schedule, &statement).unwrap();
        let mut cost = Price::default();
        for packet in stage.packets(&statement, proof, true).unwrap() {
            send(&mut vm, &relayer, &packet, &mut cost);
        }
        let spend = vault.spend(payer, &stage, &statement, known, next).unwrap();
        reject(&mut vm, &relayer, spend.clone());
        let final_packet = loop {
            let a = vm.get_account(&stage.address).unwrap();
            let packet = vault
                .next_packet(&stage, a.owner, &a.data, known, next)
                .unwrap();
            if packet.len() > 1 {
                break packet;
            }
            send(&mut vm, &relayer, &packet, &mut cost);
            assert!(cost.packets < 160);
        };
        assert_eq!(final_packet.len(), 3);
        // Branch before the last packet to test permissionless settlement
        // after the writer leaves and replay against a free publication slot.
        let mut fork = vm.clone();
        let mut control = Price::default();
        send(&mut fork, &maker, &[stage.crank(1)], &mut control);
        let spend = vault
            .spend(maker.pubkey(), &stage, &statement, known, next)
            .unwrap();
        let mut bad_root = spend.clone();
        bad_root.accounts[3].pubkey = vault.record(0);
        reject(&mut fork, &maker, bad_root);
        if mode != "transfer" {
            let mut bad = spend.clone();
            let mut high = to.to_bytes();
            high[0] ^= 1;
            bad.accounts[7].pubkey = Address::new_from_array(high);
            reject(&mut fork, &maker, bad);
        }
        send(&mut fork, &maker, &[spend], &mut control);
        reject(
            &mut fork,
            &maker,
            vault
                .spend(maker.pubkey(), &stage, &statement, known, next + 3)
                .unwrap(),
        );
        let cu = send(&mut vm, &relayer, &final_packet, &mut cost);
        assert_eq!(
            vm.get_balance(&vault.address()),
            fork.get_balance(&vault.address())
        );
        assert_eq!(vm.get_balance(&to), fork.get_balance(&to));
        assert!(vm.get_account(&stage.address).is_none());
        assert_eq!(vm.get_balance(&vault.address()).unwrap(), rent + remaining);
        let current = history(&vm, vault);
        assert_eq!(current, leased);
        assert_eq!(
            &current[next as usize * 32..],
            &statement[89 + 128..89 + 224]
        );
        if next == 2 {
            if let Some(q) = quote {
                // Ordinary bare spend left the exact quote in the pot.
                // Distribution is still possible without the sender.
                assert_eq!(vm.get_balance(&target), Some(fee));
                send(
                    &mut vm,
                    &maker,
                    &[q.distribute(verifier, maker.pubkey()).unwrap()],
                    &mut control,
                );
                assert!(vm.get_account(&target).is_none());
            }
            prefix = current;
        }
        eprintln!(
            "{mode} proof={} final_packet_cu={cu} remaining={remaining} {cost:?}",
            proof.len()
        );
    }
    assert_eq!(sponsored.get_balance(&recipient), Some(70_000_000));
    assert_eq!(sponsored.get_balance(&change), Some(30_000_000 - fee));
    assert_eq!(sponsored.get_balance(&vault.address()), Some(rent));
    assert_eq!(vm.get_balance(&recipient), Some(70_000_000));
    assert_eq!(vm.get_balance(&change), Some(30_000_000 - fee));
}

/// Use real writes and a separate freeze so a mutation cannot "pass" by
/// making a packet unbuildable. Only a verifier rejection counts.
#[test]
#[ignore = "set ROW_TRANSFER and DSIG_SOLANA_SBF_SO"]
fn altered_browser_rows() {
    use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
    let dir = PathBuf::from(std::env::var_os("ROW_TRANSFER").unwrap());
    let original = std::fs::read(dir.join("row-proof.bin")).unwrap();
    let statement = std::fs::read(dir.join("row-statement.bin")).unwrap();
    let verifier = Address::new_unique();
    let writer = Keypair::new();
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(verifier, std::env::var("DSIG_SOLANA_SBF_SO").unwrap())
        .unwrap();
    vm.airdrop(&writer.pubkey(), 10_000_000_000).unwrap();
    for (name, at) in [
        ("schedule", 0),
        ("word", 32),
        ("wiring", 4032),
        ("keccak", 6472),
        ("pointer", 19384),
        ("product", 20952),
        ("commitment", 21688),
        ("batch", 21744),
        ("lane", 23392),
        ("pair", 25960),
        ("projection", 26384),
        ("column", 44640),
        ("sibling", original.len() - 32),
        ("pow", original.len() - 16),
        ("canopy", original.len() - 8),
        ("public memo", 1),
    ] {
        let mut proof = original.clone();
        let mut public = statement.clone();
        let mut schedule = Schedule::Everyday80;
        if at == 0 {
            schedule = Schedule::Standard128;
            proof[..8].copy_from_slice(tag(schedule));
            proof[21680] = 1;
        } else if at == 1 {
            // Recompute the public digest, so failure requires transcript binding.
            public[v::PUBLIC.end - 1] ^= 1;
            let io = &public[v::PUBLIC];
            let hash = HostKeccak256.keccak256_slices(&[
                b"DRGPOOL5/EVM/SPEND/v1",
                &io[..256],
                &io[272..288],
                &io[300..],
            ]);
            public[v::DIGEST_AT..].copy_from_slice(&hash);
        } else {
            proof[at] ^= 1
        }
        let stage = RowStage::new(verifier, writer.pubkey(), schedule, &public).unwrap();
        let mut cost = Price::default();
        for packet in stage.packets(&public, &proof, false).unwrap() {
            send(&mut vm, &writer, &packet, &mut cost);
        }
        for i in 0..128 {
            let a = vm.get_account(&stage.address).unwrap();
            let phase = stage.phase(a.owner, &a.data).unwrap();
            assert_ne!(phase, COMPLETE, "accepted {name}");
            vm.expire_blockhash();
            let tx = build_zk_tx_v1(
                &[stage.crank(1)],
                &writer.pubkey(),
                &[&writer],
                vm.latest_blockhash(),
                Some(1_400_000),
            )
            .unwrap();
            if let Err(e) = vm.send_transaction(tx) {
                assert!(
                    format!("{:?}", e.err).contains("InvalidInstructionData"),
                    "{name}: {e:?}"
                );
                assert_eq!(vm.get_account(&stage.address).unwrap().data, a.data);
                eprintln!("rejected {name} at phase={phase} crank={i}");
                break;
            }
            assert!(i < 127);
        }
        send(&mut vm, &writer, &[stage.close()], &mut cost);
    }
}

#[path = "support/uniform_meter.rs"]
mod uniform_meter;

/// A protocol signer supplies only the temporary reserve. A writer with
/// too little SOL to rent the stage pays the fees, then disappears.
/// The same proof runs on a separate copy of the ordinary funded ledger.
fn leased_branch(
    vm: &mut LiteSVM,
    actors: &[Keypair; 3],
    vault: RowVault,
    statement: &[u8; STATEMENT],
    proof: &[u8],
    known: u64,
    next: u64,
    quote: Option<RowFeeQuote>,
) -> Vec<u8> {
    let [sponsor, writer, keeper] = actors;
    let initial = 3_000_000_000;
    if next == 2 {
        vm.airdrop(&sponsor.pubkey(), initial).unwrap();
        for who in [writer, keeper] {
            vm.airdrop(&who.pubkey(), 10_000_000).unwrap();
        }
    }
    let deadline = vm.get_sysvar::<solana_clock::Clock>().slot + 500;
    let stage = RowStage::new(vault.verifier, writer.pubkey(), vault.schedule, statement)
        .unwrap()
        .leased(sponsor.pubkey(), deadline);
    if let Some(q) = quote {
        q.check(&stage, statement).unwrap();
        assert!(RowFeeQuote {
            total: q.total + 1,
            ..q
        }
        .check(&stage, statement)
        .is_none());
        assert!(RowFeeQuote {
            upload_bps: q.upload_bps + 1,
            ..q
        }
        .check(&stage, statement)
        .is_none());
    }
    let packets = stage.packets(statement, proof, true).unwrap();
    let mut price = Price::default();
    let mut checks = Price::default();
    use dreggference_sdk::pool_tab::row::sweep_expired_stage;
    let lease = stage.lease.unwrap();
    let reserve = lease.reserve(vault.verifier, writer.pubkey());
    let reclaim = |early| lease.reclaim(vault.verifier, writer.pubkey(), early);
    let line = 1_500_000_000;
    if next == 2 {
        let mut setup = Price::default();
        send(
            vm,
            sponsor,
            &[lease.fund(vault.verifier, writer.pubkey(), line)],
            &mut setup,
        );
        eprintln!("lease setup {setup:?}");
    }
    assert_eq!(vm.get_balance(&reserve), Some(line));
    let post_setup = vm.get_balance(&sponsor.pubkey()).unwrap();
    if next == 2 {
        assert_eq!(post_setup + line, initial - 5000);
    }
    let mut forged = packets[0][0].clone();
    forged.accounts[1].pubkey = keeper.pubkey();
    reject(vm, writer, forged);
    let mut extended = packets[0][0].clone();
    *extended.data.last_mut().unwrap() ^= 1;
    reject(vm, writer, extended);
    let mut other = packets[0][0].clone();
    other.accounts[0].pubkey = keeper.pubkey();
    reject(vm, keeper, other);
    reject(vm, keeper, reclaim(false));
    assert_eq!(vm.get_balance(&reserve), Some(line));
    send(vm, writer, &packets[0], &mut price);
    let advance = vm.get_balance(&stage.address).unwrap() - WRITER_BOND;
    assert_eq!(vm.get_balance(&reserve), Some(line - advance));
    assert_eq!(vm.get_balance(&sponsor.pubkey()), Some(post_setup));
    // A second valid allocation of this size exceeds the available line.
    let mut second = *statement;
    second[100] ^= 1;
    let candidate = RowStage::new(vault.verifier, writer.pubkey(), vault.schedule, &second)
        .unwrap()
        .leased(sponsor.pubkey(), deadline);
    let ix = candidate.packets(&second, proof, true).unwrap()[0][0].clone();
    reject(vm, writer, ix);
    assert_eq!(vm.get_balance(&reserve), Some(line - advance));
    assert!(advance > 10_000_000);
    let start = vm.get_account(&vault.address()).unwrap();
    for (i, packet) in packets.iter().enumerate().skip(1) {
        send(vm, writer, packet, &mut price);
        if i == 1 {
            let mut abandoned = vm.clone();
            abandoned.warp_to_slot(deadline - 1);
            reject(&mut abandoned, keeper, stage.close_by(keeper.pubkey()));
            abandoned.warp_to_slot(deadline);
            let mut redirect = stage.close();
            redirect.accounts[0].pubkey = writer.pubkey();
            redirect.accounts[0].is_signer = true;
            reject(&mut abandoned, writer, redirect);
            let mut wrong = reclaim(false);
            wrong.accounts[0].pubkey = keeper.pubkey();
            reject(&mut abandoned, keeper, wrong);
            let account = abandoned.get_account(&stage.address).unwrap();
            let discover = |slot| {
                sweep_expired_stage(
                    keeper.pubkey(),
                    vault.verifier,
                    stage.address,
                    account.owner,
                    &account.data[..LEASE_HEADER],
                    slot,
                )
            };
            assert!(discover(deadline - 1).is_none());
            let recovered = discover(deadline).unwrap();
            assert_eq!(recovered, stage.close_by(keeper.pubkey()));
            let before = abandoned.get_balance(&keeper.pubkey()).unwrap();
            let sweep = send(
                &mut abandoned,
                keeper,
                &[recovered, reclaim(false)],
                &mut checks,
            );
            assert_eq!(
                abandoned.get_balance(&sponsor.pubkey()),
                Some(post_setup + line + WRITER_BOND - SWEEP_REWARD)
            );
            assert_eq!(
                abandoned.get_balance(&keeper.pubkey()),
                Some(before + SWEEP_REWARD - 5000)
            );
            assert!(abandoned.get_account(&reserve).is_none());
            assert!(abandoned.get_account(&stage.address).is_none());
            assert_eq!(abandoned.get_account(&vault.address()).unwrap(), start);
            reject(&mut abandoned, keeper, stage.close_by(keeper.pubkey()));
            eprintln!(
                "lease abandoned reserve={advance} sweep_cu={sweep} sweep_bytes={}",
                checks.bytes
            );
        }
    }
    // The race branch is willing to lose at most 29 single-signature
    // fees. Nonterminal packets cannot debit durable state. Success of
    // the *joined* closing packet reimburses that state in the same tx.
    use dreggference_sdk::pool_tab::row::market::{Attempt, RiskAccount};
    let mut fee_risk = RiskAccount::new(145_000);
    let fee_only = Attempt {
        fee: 5000,
        on_success: 0,
        on_failure: 0,
        margin: 0,
    };
    let before_cranks = vm.get_balance(&keeper.pubkey()).unwrap();
    let mut last = loop {
        let acc = vm.get_account(&stage.address).unwrap();
        let packet = vault
            .next_packet_by(keeper.pubkey(), &stage, acc.owner, &acc.data, known, next)
            .unwrap();
        if packet.len() > 1 {
            break packet;
        }
        let serial = (price.packets - packets.len()) as u64;
        if quote.is_some() {
            assert!(fee_risk.issue(serial, fee_only, 0));
        }
        send(vm, keeper, &packet, &mut price);
        if quote.is_some() {
            assert!(fee_risk.finish(serial, true));
        }
        assert!(price.packets < 100);
    };
    assert_eq!(last.len(), 2);
    let mut stalled = vm.clone();
    send(&mut stalled, keeper, &[stage.crank(1)], &mut checks);
    let mut missing = last[1].clone();
    missing.accounts.pop();
    reject(&mut stalled, keeper, missing);
    let mut redirect = last[1].clone();
    redirect.accounts.last_mut().unwrap().pubkey = keeper.pubkey();
    reject(&mut stalled, keeper, redirect);
    let mut redirect_rent = last[1].clone();
    redirect_rent.accounts[9].pubkey = keeper.pubkey();
    reject(&mut stalled, keeper, redirect_rent);
    assert_eq!(stalled.get_account(&vault.address()).unwrap(), start);
    assert_eq!(
        stalled.get_balance(&stage.address),
        Some(advance + WRITER_BOND)
    );
    stalled.warp_to_slot(deadline);
    reject(&mut stalled, keeper, last[1].clone());
    send(
        &mut stalled,
        keeper,
        &[stage.close_by(keeper.pubkey())],
        &mut checks,
    );
    assert_eq!(
        stalled.get_balance(&reserve),
        Some(line + WRITER_BOND - SWEEP_REWARD)
    );
    assert_eq!(stalled.get_account(&vault.address()).unwrap(), start);
    if let Some(q) = quote {
        let mut invalid = last.clone();
        let mut split = q.distribute(vault.verifier, keeper.pubkey()).unwrap();
        split.accounts[1].pubkey = keeper.pubkey();
        invalid.push(split);
        let before = vm.get_account(&stage.address).unwrap();
        let mut fork = vm.clone();
        fork.expire_blockhash();
        let tx = build_zk_tx_v1(
            &invalid,
            &keeper.pubkey(),
            &[keeper],
            fork.latest_blockhash(),
            Some(1_400_000),
        )
        .unwrap();
        let err = fork.send_transaction(tx).unwrap_err();
        assert!(format!("{:?}", err.err).contains("InstructionError(2,"));
        assert!(err.meta.compute_units_consumed < 1_400_000);
        assert_eq!(fork.get_account(&stage.address).unwrap(), before);
        assert_eq!(fork.get_account(&vault.address()).unwrap(), start);
        assert_eq!(fork.get_balance(&reserve), Some(line - advance));
        assert!(fork
            .get_account(&q.destination(vault.verifier).unwrap())
            .is_none());
        last = q
            .next_packet(
                &vault,
                &stage,
                before.owner,
                &before.data,
                keeper.pubkey(),
                known,
                next,
            )
            .unwrap();
        assert_eq!(last.len(), 3);
        // A second actor observes the public cursor immediately before
        // completion. Measure both balance changes and a paid late failure.
        let mut race = vm.clone();
        let rival = Keypair::new();
        race.airdrop(&rival.pubkey(), 10_000_000).unwrap();
        let winning = q
            .next_packet(
                &vault,
                &stage,
                before.owner,
                &before.data,
                rival.pubkey(),
                known,
                next,
            )
            .unwrap();
        send(&mut race, &rival, &winning, &mut Price::default());
        let early_loss = before_cranks - race.get_balance(&keeper.pubkey()).unwrap();
        let durable: u64 = winning[1].accounts[4..7]
            .iter()
            .map(|m| race.get_balance(&m.pubkey).unwrap())
            .sum();
        let rival_gain = race.get_balance(&rival.pubkey()).unwrap() - 10_000_000;
        assert_eq!(rival_gain, q.shares().unwrap()[2] - durable - 5000);
        assert_eq!(early_loss, (price.packets - packets.len()) as u64 * 5000);
        race.expire_blockhash();
        let tx = build_zk_tx_v1(
            &last,
            &keeper.pubkey(),
            &[keeper],
            race.latest_blockhash(),
            Some(1_400_000),
        )
        .unwrap();
        let serial = (price.packets - packets.len()) as u64;
        assert_eq!(fee_risk.committed(), u128::from(early_loss));
        assert!(fee_risk.issue(serial, fee_only, 0));
        let rejected = race.send_transaction(tx).unwrap_err();
        assert!(fee_risk.finish(serial, false));
        let final_loss = before_cranks - race.get_balance(&keeper.pubkey()).unwrap();
        assert_eq!(final_loss, early_loss + rejected.meta.fee);
        assert_eq!(fee_risk.committed(), u128::from(final_loss));
        assert_eq!(final_loss, 145_000);
        assert!(!fee_risk.issue(serial + 1, fee_only, 0));
        assert_eq!(race.get_balance(&reserve), Some(line));
        assert_eq!(
            race.get_balance(&sponsor.pubkey()),
            Some(post_setup + q.shares().unwrap()[0])
        );
        eprintln!("late takeover: early loss={early_loss} with failed packet={final_loss} rival gain={rival_gain}");
    }
    let uploader_before = vm.get_balance(&writer.pubkey()).unwrap();
    let keeper_before = vm.get_balance(&keeper.pubkey()).unwrap();
    let cu = send(vm, keeper, &last, &mut price);
    assert_eq!(vm.get_balance(&reserve), Some(line));
    let capital = quote.map_or(0, |q| q.shares().unwrap()[0]);
    assert_eq!(
        vm.get_balance(&sponsor.pubkey()),
        Some(post_setup + capital)
    );
    if let Some(q) = quote {
        let shares = q.shares().unwrap();
        assert_eq!(shares, [70_000, 210_000, 3_220_000]);
        assert_eq!(
            vm.get_balance(&writer.pubkey()),
            Some(uploader_before + WRITER_BOND + shares[1])
        );
        let durable: u64 = last[1].accounts[4..7]
            .iter()
            .map(|a| vm.get_balance(&a.pubkey).unwrap())
            .sum();
        assert_eq!(
            vm.get_balance(&keeper.pubkey()),
            Some(keeper_before + shares[2] - durable - 5000)
        );
        assert!(vm
            .get_account(&q.destination(vault.verifier).unwrap())
            .is_none());
        reject(vm, keeper, last[2].clone());
        eprintln!(
            "fee split {shares:?} durable={durable} uploads={} finishing={}",
            packets.len(),
            price.packets - packets.len()
        );
    }
    let mut recall = vm.clone();
    send(&mut recall, sponsor, &[reclaim(true)], &mut checks);
    assert_eq!(
        recall.get_balance(&sponsor.pubkey()),
        Some(post_setup + capital + line - 5000)
    );
    assert!(recall.get_account(&reserve).is_none());
    assert!(vm.get_account(&stage.address).is_none());
    eprintln!(
        "leased proof={} advance={advance} final_cu={cu} {price:?}",
        proof.len()
    );
    history(vm, vault)
}

#[test]
fn fee_rounding_conserves_lamports() {
    assert!(v::fee_shares(0, 0, 0).is_none());
    assert!(v::fee_shares(100, u16::MAX, u16::MAX).is_none());
    assert!(v::fee_shares(100, 1, 9999).is_none());
    for amount in [1, 9_999, 10_000, 10_001, 3_500_000, u64::MAX] {
        for (i, j) in [(0, 0), (200, 600), (0, 9999), (4999, 5000)] {
            let [a, b, c] = v::fee_shares(amount, i, j).unwrap();
            assert_eq!(a as u128, amount as u128 * i as u128 / 10_000);
            assert_eq!(b as u128, amount as u128 * j as u128 / 10_000);
            assert_eq!(a + b + c, amount);
            assert!(c > 0);
        }
    }
}

#[test]
fn admission_holds_survive_stopping_and_exhaustion() {
    use dreggference_sdk::pool_tab::row::market::{minimum_robust, Attempt, RiskAccount};
    assert_eq!(
        minimum_robust(200, 600, [5000, 105000, 3071080]),
        Some(3338129)
    );
    let packet = Attempt {
        fee: 5000,
        on_success: 0,
        on_failure: 0,
        margin: 0,
    };
    let mut risk = RiskAccount::new(145000);
    for i in 0..29 {
        assert!(risk.issue(i, packet, 0));
        assert_eq!(risk.committed(), u128::from(i + 1) * 5000);
        assert!(!risk.issue(i + 1, packet, 0));
        assert!(risk.finish(i, false));
        assert!(!risk.finish(i, false));
    }
    assert!(!risk.issue(29, packet, 0));
    assert_eq!(risk.required(packet), Some(5000));
    let mut safe = RiskAccount::new(0);
    let terminal = Attempt {
        on_success: 2926080,
        margin: 500,
        ..packet
    };
    assert_eq!(safe.required(terminal), Some(2931580));
    assert!(!safe.issue(0, terminal, 2931579));
    assert!(safe.issue(0, terminal, 2931580));
    assert!(!safe.finish(1, true));
    assert_eq!(safe.committed(), 2931580);
    assert!(safe.finish(0, true));
    assert!(!safe.issue(0, terminal, 2931580));
}

#[test]
#[ignore = "two partial allocations and sponsor wind-down on local SBF"]
fn sponsor_exit_turns() {
    let verifier = Address::new_unique();
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(verifier, std::env::var("DSIG_SOLANA_SBF_SO").unwrap())
        .unwrap();
    let sponsor = Keypair::new();
    let writer = Keypair::new();
    let rival = Keypair::new();
    vm.airdrop(&sponsor.pubkey(), 4_000_000_000).unwrap();
    for key in [&writer, &rival] {
        vm.airdrop(&key.pubkey(), 10_000_000).unwrap();
    }
    let deadline = vm.get_sysvar::<solana_clock::Clock>().slot + 50;
    let lease = dreggference_sdk::pool_tab::row::RentLease {
        sponsor: sponsor.pubkey(),
        deadline,
    };
    let reserve = lease.reserve(verifier, writer.pubkey());
    let principal = 3_000_000_000;
    let mut setup = Price::default();
    send(
        &mut vm,
        &sponsor,
        &[lease.fund(verifier, writer.pubkey(), principal)],
        &mut setup,
    );
    let before = vm.get_balance(&sponsor.pubkey()).unwrap();
    // No proof is needed to abandon a first packet. Neither fixture can spend.
    let mut proof = vec![0; 77_072];
    proof[..8].copy_from_slice(tag(Schedule::Everyday80));
    let mut stages = Vec::new();
    for id in [3, 4] {
        let statement = [id; STATEMENT];
        let stage = RowStage::new(verifier, writer.pubkey(), Schedule::Everyday80, &statement)
            .unwrap()
            .leased(sponsor.pubkey(), deadline);
        let first = stage.packets(&statement, &proof, false).unwrap().remove(0);
        send(&mut vm, &writer, &first, &mut setup);
        stages.push((stage, first));
    }
    assert!(lease.exit_budget(deadline - 1, 2, 5000).is_none());
    assert!(lease.exit_budget(deadline, 2, u64::MAX).is_none());
    let cap = lease.exit_budget(deadline, 2, 5000).unwrap();
    assert_eq!(cap, 15_000);
    vm.warp_to_slot(deadline);
    for races in 0..4 {
        let mut fork = vm.clone();
        let mut price = Price::default();
        let mut own = 0;
        for (i, (stage, first)) in stages.iter().enumerate() {
            let acc = fork.get_account(&stage.address).unwrap();
            let header = Some((stage.address, acc.owner, &acc.data[..LEASE_HEADER]));
            let ix = lease
                .exit_turn(verifier, writer.pubkey(), deadline, header)
                .unwrap();
            assert!(lease
                .exit_turn(verifier, rival.pubkey(), deadline, header)
                .is_none());
            if races & (1 << i) != 0 {
                send(
                    &mut fork,
                    &rival,
                    &[stage.close_by(rival.pubkey())],
                    &mut setup,
                );
                let cash = fork.get_balance(&sponsor.pubkey()).unwrap();
                reject(&mut fork, &sponsor, ix);
                assert_eq!(fork.get_balance(&sponsor.pubkey()), Some(cash - 5_000));
            } else {
                send(&mut fork, &sponsor, &[ix], &mut price);
                own += 1;
            }
            // The mutation in Veil reopens this exact stage. SBF refuses.
            reject(&mut fork, &writer, first[0].clone());
            assert!(fork.get_account(&stage.address).is_none());
        }
        send(
            &mut fork,
            &sponsor,
            &[lease
                .exit_turn(verifier, writer.pubkey(), deadline, None)
                .unwrap()],
            &mut price,
        );
        assert!(fork.get_account(&reserve).is_none());
        let returned = fork.get_balance(&sponsor.pubkey()).unwrap() - before;
        assert_eq!(
            returned + cap,
            principal + 2 * (WRITER_BOND - SWEEP_REWARD) + own * SWEEP_REWARD
        );
        eprintln!("two-stage exit rival_mask={races} own={own} fee_cap={cap} returned={returned}");
    }
}

#[path = "support/row_invoice.rs"]
mod row_invoice;

#[test]
#[ignore = "local Chrome with row WASM and DSIG_SOLANA_SBF_SO"]
fn funded_browser_invoice_route() {
    row_invoice::exercise(false);
}

#[test]
#[ignore = "local Chrome with row WASM and DSIG_SOLANA_SBF_SO"]
fn funded_browser_paid_invoice_route() {
    row_invoice::exercise(true);
}

#[path = "support/row_reverse_order.rs"]
mod row_reverse_order;

#[test]
#[ignore = "interactive local bank for scripts/reverse_order.py"]
fn reverse_order() {
    row_reverse_order::exercise();
}

#[path = "support/agave_wallet.rs"]
mod agave_wallet;

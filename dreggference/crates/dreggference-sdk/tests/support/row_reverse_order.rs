//! Local bank and maker approval for reverse_order.py. The browser pipes
//! never send a receiving key to this process. The fill, as with any
//! native JSP2 deposit, reveals its public invoice including owner and salt.
use super::*;
use dreggference_sdk::{
    dreggfi_router::ChainDomain,
    payment_intent::{Error, PaymentLimits, ReverseAction, ReverseObservation},
};
use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use dsig_solana_wire::row_order::{EXPIRED, FILLED, MAGIC};
use row_invoice::decode;
use solana_clock::Clock;
use std::io;

#[path = "intent_fixture.rs"]
mod intent_fixture;
#[path = "named_fixture.rs"]
mod named_fixture;
#[path = "reverse_solver.rs"]
mod reverse_solver;
#[path = "capability_directory.rs"]
mod routes;

fn read() -> String {
    let mut line = String::new();
    assert_ne!(
        io::stdin().read_line(&mut line).unwrap(),
        0,
        "missing handoff"
    );
    line.trim().to_owned()
}

fn bytes<const N: usize>() -> [u8; N] {
    decode(&read()).try_into().unwrap()
}

pub(super) fn exercise() {
    let vault = RowVault {
        verifier: Keypair::new().pubkey(),
        genesis: Keypair::new().pubkey().to_bytes(),
        schedule: Schedule::Everyday80,
    };
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(vault.verifier, std::env::var("DSIG_SOLANA_SBF_SO").unwrap())
        .unwrap();
    let cold_cost = dreggference_sdk::payment_intent::solver::fill_debit(0, 0, 5000, |size| {
        vm.minimum_balance_for_rent_exemption(size)
    })
    .unwrap();
    println!(
        "\n@bank {} {} {} {}",
        hex(&vault.scope()),
        hex(vault.verifier.as_ref()),
        hex(&vault.genesis),
        cold_cost
    );
    let unrelated = RowVault {
        schedule: Schedule::Standard128,
        ..vault
    };
    let sender = Keypair::new();
    vm.airdrop(&sender.pubkey(), 100_000_000).unwrap();
    let independent_deposit = unrelated.deposit(
        sender.pubkey(),
        0,
        1_000_000,
        Keypair::new().pubkey().to_bytes(),
        [13; 24],
    );
    send(
        &mut vm,
        &sender,
        &[independent_deposit],
        &mut Price::default(),
    );
    assert_eq!(
        vm.get_balance(&sender.pubkey()).unwrap()
            + vm.get_balance(&unrelated.address()).unwrap()
            + vm.get_balance(&unrelated.record(0)).unwrap()
            + 5000,
        100_000_000
    );
    // The same LiteSVM bank, deployed program and vault for both makers.
    let count: usize = read().parse().unwrap();
    assert!((1..=3).contains(&count));
    for _ in 0..count {
        run(&mut vm, vault, unrelated);
    }
}

fn destination() -> RowVault {
    RowVault {
        verifier: Address::new_from_array(bytes()),
        genesis: bytes(),
        schedule: Schedule::Everyday80,
    }
}

fn origin() -> ChainDomain {
    ChainDomain::Evm {
        chain_id: read().parse().unwrap(),
        vault_address: bytes(),
        pool_id: bytes(),
    }
}

fn book_path(token: &[u8; 16]) -> PathBuf {
    PathBuf::from("/tmp").join(format!("dww-maker.{}", hex(token)))
}

#[test]
#[ignore = "isolated wallet for reverse_order.py"]
fn maker() {
    let token = dreggference_sdk::dreggfi_router::draw_os_bytes().unwrap();
    let root = book_path(&token);
    let mut builder = std::fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(&root).unwrap();
    let dir = intent_fixture::Wallet::new(root, bytes());
    println!("\n@book {}", hex(&token));
    let vault = destination();
    let issuer = bytes::<32>();
    let payer = named_fixture::Payer::new();
    println!("@payer {}", hex(&payer.descriptor()));
    let amount: u64 = read().parse().unwrap();
    let descriptor = bytes::<1728>();
    let sealed = decode(&read());
    let approved = payer.approve(vault, &descriptor, amount, issuer, &sealed);
    println!(
        "@approved {} {}",
        hex(&approved.invoice_pin()),
        hex(&approved.commitment())
    );
    let id = bytes::<32>();
    let pda = Address::find_program_address(&[MAGIC, &id], &vault.verifier).0;
    println!("@pda {}", hex(pda.as_ref()));
    let terms = Terms::decode(&bytes::<{ Terms::LEN }>()).unwrap();
    terms.validate().unwrap();
    assert_eq!(terms.intent_id(), id);
    assert_eq!(pda, vault.outcome(&terms));
    let origin = origin();
    let maker = bytes();
    let wrapper = bytes();
    let spine = bytes();
    let grace = read().parse().unwrap();
    let rate: u64 = read().parse().unwrap();
    let quote: u64 = read().parse().unwrap();
    let debit_cap: u128 = read().parse().unwrap();
    let gas_limit: u64 = read().parse().unwrap();
    let principal = u128::from(amount) * u128::from(rate);
    let total = principal.checked_add(u128::from(quote)).unwrap();
    assert!(total.checked_add(u128::from(gas_limit)).unwrap() <= debit_cap);
    let payout = bytes();
    let now = read().parse().unwrap();
    let expiry: u64 = read().parse().unwrap();
    // The wallet prices the approved amount itself, independently of the order body.
    let limits = PaymentLimits {
        origin,
        maker,
        wrapper,
        spine,
        grace,
        asset: [0; 32],
        principal,
        max_fee: quote,
        valid_from: now,
        valid_until: expiry + 1,
    };
    routes::with_route(&terms, quote, now, payout, |route| {
        let payment = intent_fixture::approve(&dir, &approved, route, &limits, &terms, now);
        let empty = bytes::<320>();
        assert!(dir.open().can_fund(&payment, &empty, now).unwrap());
        assert!(payment.funding_price_limit(total, gas_limit).is_err());
        assert!(payment.funding_price_limit(debit_cap, 0).is_err());
        let max_price = payment.funding_price_limit(debit_cap, gas_limit).unwrap();
        assert!(total + u128::from(gas_limit) * max_price <= debit_cap);
        assert!(total + u128::from(gas_limit) * (max_price + 1) > debit_cap);
        println!(
            "@authorize {} {}",
            hex(&payment.terms().encode()),
            max_price
        );
    });
    // The local chain driver drops the funding reply and closes this pipe.
    let mut eof = String::new();
    assert_eq!(io::stdin().read_line(&mut eof).unwrap(), 0);
}

#[test]
#[ignore = "restart payer using only private storage and authenticated reads"]
fn resume() {
    let dir = intent_fixture::Wallet::reopen(book_path(&bytes()), bytes());
    let book = dir.open();
    let vault = destination();
    let cm = bytes();
    let saved = book.lookup(cm).unwrap().unwrap();
    println!(
        "\n@read {} {}",
        hex(&saved.terms().intent_id()),
        if saved.terminal().is_some() {
            "terminal"
        } else {
            "pending"
        }
    );
    let observation = ReverseObservation {
        intent: saved.terms().intent_id(),
        origin: origin(),
        adapter: bytes(),
        timestamp: read().parse().unwrap(),
        escrow: &bytes::<320>(),
        deadline: read().parse().unwrap(),
        pin: bytes(),
    };
    let mut wrong = observation;
    wrong.adapter[0] ^= 1;
    assert!(matches!(
        book.resume_reverse(cm, vault, wrong),
        Err(Error::WrongOrigin)
    ));
    assert!(matches!(
        book.resume_reverse(
            cm,
            vault,
            ReverseObservation {
                escrow: &[],
                ..observation
            }
        ),
        Err(Error::WrongEscrow)
    ));
    let (payment, action) = book.resume_reverse(cm, vault, observation).unwrap();
    assert!(!book
        .can_fund(&payment, &[0; 320], payment.terms().expiry_timestamp - 1)
        .unwrap());
    let escrow = observation.escrow;
    let pin = observation.pin;
    match action {
        ReverseAction::CheckDestination { invoice } => {
            intent_fixture::check_funded(&dir, &payment, escrow, pin);
            println!(
                "@action destination {} {} {}",
                hex(&payment.terms().encode()),
                hex(&invoice),
                hex(&payment.payout())
            );
        }
        ReverseAction::WaitThrough(deadline) => {
            intent_fixture::check_refund_request(&dir, &payment, escrow, deadline, pin);
            assert!(matches!(
                book.resume_reverse(
                    cm,
                    vault,
                    ReverseObservation {
                        timestamp: deadline,
                        ..observation
                    }
                )
                .unwrap()
                .1,
                ReverseAction::WaitThrough(_)
            ));
            assert!(matches!(
                book.resume_reverse(
                    cm,
                    vault,
                    ReverseObservation {
                        timestamp: deadline + 1,
                        ..observation
                    }
                )
                .unwrap()
                .1,
                ReverseAction::Collect { .. }
            ));
            println!("@action wait {deadline}");
        }
        ReverseAction::Collect { adapter, calldata } => {
            if observation.deadline == 0 {
                intent_fixture::check_uncollected(&dir, &payment, escrow, pin);
            }
            println!("@action collect {} {}", hex(&adapter), hex(&calldata));
        }
        ReverseAction::Paid | ReverseAction::Refunded => {
            let paid = action == ReverseAction::Paid;
            intent_fixture::observe(&dir, &payment, escrow, pin, paid);
            println!("@action {}", if paid { "paid" } else { "refunded" });
            if read() == "ack" {
                std::fs::remove_dir_all(&dir.root).unwrap();
            }
        }
    }
}

fn run(vm: &mut LiteSVM, vault: RowVault, unrelated: RowVault) {
    let terms = Terms::decode(&bytes::<{ Terms::LEN }>()).unwrap();
    terms.validate().unwrap();
    let invoice = bytes::<169>();
    let payout = bytes();
    let amount = terms.min_buy_amount.try_into().unwrap();
    let pda = vault.outcome(&terms);
    assert!(vm.get_account(&pda).is_none());
    let fill = match read().as_str() {
        "fill" => true,
        "expire" => false,
        _ => panic!("unsupported bank action"),
    };
    reverse_solver::execute(vm, vault, &terms, &invoice, payout, fill);
    let account = vm.get_account(&pda).unwrap();
    assert_eq!(account.owner, vault.verifier);
    // Trusted observer. Never accept a solver-supplied record. Include
    // independent accounts from the same bank to exercise the Merkle path.
    let record = |key: Address| {
        let a = vm.get_account(&key).unwrap();
        assert_eq!(a.owner, vault.verifier);
        format!(
            "{}{}{}{}",
            hex(a.owner.as_ref()),
            hex(&vault.genesis),
            hex(key.as_ref()),
            hex(&a.data)
        )
    };
    println!(
        "@checkpoint {} {} {}",
        record(pda),
        record(unrelated.address()),
        record(unrelated.record(0))
    );
    if fill {
        withdraw(vm, vault, amount);
        assert_eq!(vm.get_account(&pda), Some(account));
    }
    println!("@complete");
}

// A refusal has to reach SBF, consume only the signature fee, and leave
// every non-payer account unchanged, including any existing outcome.
fn refused(bank: &LiteSVM, payer: &Keypair, ix: &Instruction) {
    let mut fork = bank.clone();
    fork.expire_blockhash();
    let tx = build_zk_tx_v1(
        std::slice::from_ref(ix),
        &payer.pubkey(),
        &[payer],
        fork.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let error = fork.send_transaction(tx).unwrap_err();
    assert!(format!("{:?}", error.err).contains("InstructionError(0,"));
    assert!(error.meta.compute_units_consumed < 1_400_000);
    assert_eq!(error.meta.fee, 5000);
    assert_eq!(
        fork.get_balance(&payer.pubkey()).unwrap() + error.meta.fee,
        bank.get_balance(&payer.pubkey()).unwrap()
    );
    for a in &ix.accounts[1..] {
        assert_eq!(fork.get_account(&a.pubkey), bank.get_account(&a.pubkey));
    }
}

fn at(bank: &mut LiteSVM, when: u64) {
    let mut clock = bank.get_sysvar::<Clock>();
    clock.unix_timestamp = when.try_into().unwrap();
    bank.set_sysvar(&clock);
}

fn wallet_reply(vm: &LiteSVM, vault: RowVault, expected: &[bool]) -> String {
    let mut hits = Vec::new();
    loop {
        let line = read();
        if let Some(nf) = line.strip_prefix('?') {
            let spent = row_invoice::marker(vm, vault, nf);
            hits.push(spent);
            println!("@spent {}", u8::from(spent));
        } else {
            assert_eq!(hits, expected);
            return line;
        }
    }
}

// The recipient has no SOL before the exit. The fee is paid from the
// gross amount to the lease provider, writer and closing relayer.
fn withdraw(vm: &mut LiteSVM, vault: RowVault, amount: u64) {
    // The recipient chooses both addresses before the exit quote. This
    // process never has a keypair for either account.
    println!("@destination");
    let recipient = Address::new_from_array(bytes::<32>());
    let onward = Address::new_from_array(bytes::<32>());
    assert_ne!(recipient, onward);
    assert!(vm.get_account(&onward).is_none());
    let sponsor = Keypair::new();
    let writer = Keypair::new();
    let closer = Keypair::new();
    let capital = 2_000_000_000;
    for who in [&sponsor, &writer, &closer] {
        vm.airdrop(&who.pubkey(), capital).unwrap();
    }
    let backing = vm.get_balance(&vault.address()).unwrap();
    assert!(vm.get_account(&recipient).is_none());
    let state = vault
        .snapshot(8, |k| vm.get_account(&k).map(|a| (a.owner, a.data)))
        .unwrap();
    let quote = RowExitQuote {
        recipient,
        gross: amount,
        fee: RowFeeQuote {
            total: 2_000_000,
            capital_bps: 200,
            upload_bps: 600,
            sponsor: sponsor.pubkey(),
            writer: writer.pubkey(),
        },
    };
    assert!(quote.covers([40_000, 120_000, 1_700_000], amount - 2_000_000));
    let request = row_invoice::payment_request(vm, vault, None, recipient, Some(quote));
    println!("@withdraw {request}");
    let raw = decode(&wallet_reply(vm, vault, &[false, false]));
    let public = raw[..352].try_into().unwrap();
    let statement = v::statement(public, raw[352..384].try_into().unwrap());
    let stage = RowStage::new(vault.verifier, writer.pubkey(), vault.schedule, &statement)
        .unwrap()
        .leased(sponsor.pubkey(), vm.get_sysvar::<Clock>().slot + 2_000);
    quote.check(&stage, &statement).unwrap();
    let lease = stage.lease.unwrap();
    let advance = 1_500_000_000;
    let mut setup = Price::default();
    send(
        vm,
        &sponsor,
        &[lease.fund(vault.verifier, writer.pubkey(), advance)],
        &mut setup,
    );
    let mut cost = Price::default();
    for packet in stage.packets(&statement, &raw[384..], true).unwrap() {
        send(vm, &writer, &packet, &mut cost);
    }
    let uploads = cost.packets as u64;
    while let Some(a) = vm.get_account(&stage.address) {
        let packet = quote
            .next_packet(
                &vault,
                &stage,
                a.owner,
                &a.data,
                closer.pubkey(),
                state.first,
                state.next(),
            )
            .unwrap();
        send(vm, &closer, &packet, &mut cost);
        assert!(cost.packets < 100);
    }
    let mut rent = 0;
    for nf in public[64..128].chunks_exact(32) {
        let addr = vault.spent_marker(nf.try_into().unwrap());
        let a = vm.get_account(&addr).unwrap();
        assert_eq!(a.owner, vault.verifier);
        assert_eq!(a.data, v::SPENT);
        assert_eq!(
            a.lamports,
            vm.minimum_balance_for_rent_exemption(a.data.len())
        );
        rent += a.lamports;
    }
    let [s, w, k] = quote.fee.shares().unwrap();
    assert_eq!(
        vm.get_balance(&lease.reserve(vault.verifier, writer.pubkey())),
        Some(advance)
    );
    assert_eq!(
        vm.get_balance(&writer.pubkey()),
        Some(capital + w - uploads * 5000)
    );
    assert_eq!(
        vm.get_balance(&sponsor.pubkey()),
        Some(capital + s - advance - 5000)
    );
    assert_eq!(
        vm.get_balance(&closer.pubkey()),
        Some(capital + k - rent - (cost.packets as u64 - uploads) * 5000)
    );
    let net = quote.net().unwrap();
    assert_eq!(vm.get_balance(&recipient), Some(net));
    assert_eq!(vm.get_balance(&vault.address()), Some(backing - amount));
    assert!(vm.get_account(&vault.record(state.next())).is_none());
    assert_eq!(
        row_invoice::payment_request(vm, vault, None, recipient, Some(quote)),
        request
    );
    eprintln!(
        "withdraw gross={amount} net={net} rent={rent} proof={} setup={setup:?} spend={cost:?}",
        raw.len() - 384
    );
    // Demonstrate control of the withdrawn funds in a separate transaction.
    let transfer = Instruction {
        program_id: solana_system_interface::program::ID,
        accounts: vec![
            solana_instruction::AccountMeta::new(recipient, true),
            solana_instruction::AccountMeta::new(onward, false),
        ],
        data: [&2u32.to_le_bytes()[..], &1_000_000u64.to_le_bytes()].concat(),
    };
    // Only a blockhash crosses to the signer. Reconstruct its expected
    // legacy System transfer independently, including the fee payer.
    vm.expire_blockhash();
    let mut tx = solana_transaction::Transaction::new_with_payer(&[transfer], Some(&recipient));
    tx.message.recent_blockhash = vm.latest_blockhash();
    println!("@onward {}", hex(tx.message.recent_blockhash.as_ref()));
    tx.signatures[0] = bytes::<64>().into();
    tx.verify().unwrap();
    let spend = vm.send_transaction(tx).unwrap();
    assert_eq!(vm.get_balance(&recipient), Some(net - 1_005_000));
    assert_eq!(vm.get_balance(&onward), Some(1_000_000));
    eprintln!("onward 1000000 cu={}", spend.compute_units_consumed);
    println!("@withdrawn");
    assert_eq!(wallet_reply(vm, vault, &[true]), "done");
}

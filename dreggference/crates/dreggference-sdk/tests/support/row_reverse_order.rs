//! Local bank and maker approval for reverse_order.py. The browser pipes
//! never send a receiving key to this process. The fill, as with any
//! native JSP2 deposit, reveals its public invoice including owner and salt.
use super::*;
use dreggference_sdk::{
    dreggfi_router::ChainDomain,
    payment_intent::{PaymentBook, PaymentLimits},
};
use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::row_order::{EXPIRED, FILLED, MAGIC};
use row_invoice::decode;
use solana_clock::Clock;
use std::io;

#[path = "intent_fixture.rs"]
mod intent_fixture;
#[path = "named_fixture.rs"]
mod named_fixture;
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
    let dir = PathBuf::from(std::env::var_os("REVERSE_BOOK").unwrap());
    let vault = RowVault {
        verifier: Keypair::new().pubkey(),
        genesis: Keypair::new().pubkey().to_bytes(),
        schedule: Schedule::Everyday80,
    };
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(vault.verifier, std::env::var("DSIG_SOLANA_SBF_SO").unwrap())
        .unwrap();
    println!(
        "\n@bank {} {} {}",
        hex(&vault.scope()),
        hex(vault.verifier.as_ref()),
        hex(&vault.genesis)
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
    for i in 0..count {
        let book = dir.join(i.to_string());
        std::fs::create_dir(&book).unwrap();
        run(&mut vm, vault, unrelated, book);
    }
}

fn run(vm: &mut LiteSVM, vault: RowVault, unrelated: RowVault, dir: PathBuf) {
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
    let origin = ChainDomain::Evm {
        chain_id: read().parse().unwrap(),
        vault_address: bytes(),
        pool_id: bytes(),
    };
    let maker = bytes();
    let wrapper = bytes();
    let spine = bytes();
    let grace = read().parse().unwrap();
    let total: u128 = read().parse().unwrap();
    let payout = bytes();
    let now = read().parse().unwrap();
    let expiry: u64 = read().parse().unwrap();
    // The signed quote includes one wei inside the fixed ETH price.
    let limits = PaymentLimits {
        origin,
        maker,
        wrapper,
        spine,
        grace,
        asset: [0; 32],
        principal: total.checked_sub(1).unwrap(),
        max_fee: 1,
        valid_from: now,
        valid_until: expiry + 1,
    };
    routes::with_route(&terms, 1, now, payout, |route| {
        let payment = intent_fixture::approve(&dir, &approved, route, &limits, &terms, now);
        let empty = bytes::<320>();
        assert!(PaymentBook::open(&dir)
            .unwrap()
            .can_fund(&payment, &empty, now)
            .unwrap());
        println!("@authorize {}", hex(&payment.terms().encode()));
    });
    drop(approved);
    let funded = bytes::<320>();
    let pin = bytes::<32>();
    assert_eq!(
        pin,
        HostKeccak256.keccak256_slices(&[vault.verifier.as_ref(), &vault.genesis, pda.as_ref(),])
    );
    let fill = match read().as_str() {
        "fill" => true,
        "expire" => false,
        _ => panic!("unsupported bank action"),
    };
    let payment = PaymentBook::open(&dir)
        .unwrap()
        .lookup(terms.target_proceeds_cm)
        .unwrap()
        .unwrap();
    intent_fixture::check_funded(&dir, &payment, &funded, pin);
    assert_eq!(payment.payout(), payout);
    let terms = payment.terms();
    let approved = PaymentBook::open(&dir)
        .unwrap()
        .restore_invoice(vault, &payment)
        .unwrap();
    execute(
        vm,
        vault,
        terms,
        approved.row_invoice(),
        payment.payout(),
        fill,
    );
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
    if !fill {
        intent_fixture::check_refund_request(
            &dir,
            &payment,
            &bytes::<320>(),
            read().parse().unwrap(),
            pin,
        );
        let uncollected = bytes::<320>();
        let uncollected_pin = bytes::<32>();
        intent_fixture::check_uncollected(&dir, &payment, &uncollected, uncollected_pin);
    }
    let decided = bytes::<320>();
    let final_pin = bytes::<32>();
    intent_fixture::observe(&dir, &payment, &funded, pin, &decided, final_pin, fill);
    println!("@observed");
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

fn execute(
    vm: &mut LiteSVM,
    vault: RowVault,
    terms: &Terms,
    invoice: &[u8],
    payout: [u8; 20],
    fill: bool,
) {
    let solver = Keypair::new();
    let closer = Keypair::new();
    for key in [&solver, &closer] {
        vm.airdrop(&key.pubkey(), 100_000_000).unwrap();
    }
    let pda = vault.outcome(terms);
    let amount = u64::try_from(terms.min_buy_amount).unwrap();
    let pool_before = vm.get_account(&vault.address());
    let first = if pool_before.is_some() {
        vault
            .snapshot(8, |k| vm.get_account(&k).map(|a| (a.owner, a.data)))
            .unwrap()
            .next()
    } else {
        0
    };
    let fill_ix = vault
        .fill_order(solver.pubkey(), first, terms, invoice, payout)
        .unwrap();
    let expire_ix = vault.expire_order(closer.pubkey(), terms).unwrap();
    let expiry = terms.expiry_timestamp;
    at(vm, expiry);
    refused(vm, &closer, &expire_ix);
    // Bypass client validation. Test the on-chain pin even for changes
    // that leave the amount, salt and commitment intact.
    let start = fill_ix.data.len() - 20 - invoice.len();
    for offset in [start + 41, start + 81, start + 105, start + 137] {
        let mut wrong = fill_ix.clone();
        wrong.data[offset] ^= 1;
        refused(vm, &solver, &wrong);
    }
    let stale = vault
        .fill_order(solver.pubkey(), first + 1, terms, invoice, payout)
        .unwrap();
    refused(vm, &solver, &stale);
    let mut wrong = fill_ix.clone();
    wrong.accounts.last_mut().unwrap().pubkey = Keypair::new().pubkey();
    refused(vm, &solver, &wrong);
    let mut zero = fill_ix.clone();
    zero.data[start + invoice.len()..].fill(0);
    refused(vm, &solver, &zero);

    let (payer, ix, kind, paid, payer_id) = if fill {
        (&solver, &fill_ix, FILLED, amount, payout)
    } else {
        at(vm, expiry + 1);
        refused(vm, &solver, &fill_ix);
        (&closer, &expire_ix, EXPIRED, 0, [0; 20])
    };
    let mut cost = Price::default();
    send(vm, payer, std::slice::from_ref(ix), &mut cost);
    let outcome = vault
        .read_outcome(terms, |k| vm.get_account(&k).map(|a| (a.owner, a.data)))
        .unwrap();
    assert_eq!(outcome.kind, kind);
    assert_eq!(outcome.payer, payer.pubkey().to_bytes());
    assert_eq!(outcome.payee, payer_id);
    assert_eq!(outcome.timestamp, expiry + u64::from(!fill));
    assert_eq!(
        outcome.encode().as_slice(),
        vm.get_account(&pda).unwrap().data
    );
    let rent = |addr| {
        let account = vm.get_account(&addr).unwrap();
        let min = vm.minimum_balance_for_rent_exemption(account.data.len());
        assert_eq!(
            account.lamports,
            min + if addr == vault.address() { paid } else { 0 }
        );
        min
    };
    let mut durable = rent(pda);
    if fill {
        if pool_before.is_none() {
            durable += rent(vault.address());
        }
        durable += rent(vault.record(first));
        let s = vault
            .snapshot(8, |k| vm.get_account(&k).map(|a| (a.owner, a.data)))
            .unwrap();
        assert_eq!(&s.leaves[first as usize * 32..], &terms.target_proceeds_cm);
        assert_eq!(
            s.capsules.last(),
            Some(&(first, invoice[137..].try_into().unwrap()))
        );
        // Replay with a fresh, correct append index while still timely.
        let next = vault
            .fill_order(solver.pubkey(), first + 1, terms, invoice, payout)
            .unwrap();
        refused(vm, &solver, &next);
    } else {
        assert_eq!(vm.get_account(&vault.address()), pool_before);
        assert!(vm.get_account(&vault.record(first)).is_none());
    }
    assert_eq!(
        vm.get_balance(&payer.pubkey()),
        Some(100_000_000 - paid - durable - 5000)
    );
    assert_eq!(
        vm.get_balance(&if fill {
            closer.pubkey()
        } else {
            solver.pubkey()
        }),
        Some(100_000_000)
    );
    at(vm, expiry + 1);
    refused(vm, &closer, &expire_ix);
    refused(vm, &solver, &fill_ix);
    eprintln!("destination kind={kind} deposit={paid} rent={durable} fee=5000 {cost:?}");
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
    let owner = Keypair::new();
    let recipient = owner.pubkey();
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
    let onward = Keypair::new().pubkey();
    let mut spend = Price::default();
    let transfer = Instruction {
        program_id: solana_system_interface::program::ID,
        accounts: vec![
            solana_instruction::AccountMeta::new(recipient, true),
            solana_instruction::AccountMeta::new(onward, false),
        ],
        data: [&2u32.to_le_bytes()[..], &1_000_000u64.to_le_bytes()].concat(),
    };
    send(vm, &owner, &[transfer], &mut spend);
    assert_eq!(vm.get_balance(&recipient), Some(net - 1_005_000));
    assert_eq!(vm.get_balance(&onward), Some(1_000_000));
    eprintln!("onward 1000000 {spend:?}");
    println!("@withdrawn");
    assert_eq!(wallet_reply(vm, vault, &[true]), "done");
}

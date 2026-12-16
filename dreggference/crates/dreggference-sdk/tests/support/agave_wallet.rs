//! Only interactive test keys and the known private validator are used.
//! All bank reads and signing blockhashes come from the loopback controller.
use super::*;
use dreggference_sdk::spine_vault::ix_fund_zk_spine_vault as transfer;
use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use row_invoice::decode;
use solana_transaction::Transaction;

#[path = "recovery.rs"]
mod recovery;

fn read() -> String {
    let mut line = String::new();
    assert!(std::io::stdin().read_line(&mut line).unwrap() > 0);
    line.trim().to_owned()
}
fn bytes<const N: usize>() -> [u8; N] {
    decode(&read()).try_into().unwrap()
}
fn account(k: Address) -> Option<(Address, Vec<u8>)> {
    println!("@account {}", k);
    let x = read();
    if x == "-" {
        return None;
    }
    let b = decode(&x);
    Some((
        Address::from(<[u8; 32]>::try_from(&b[..32]).unwrap()),
        b[32..].to_vec(),
    ))
}
fn blockhash() -> solana_message::Hash {
    println!("@hash");
    read().parse().unwrap()
}
fn post(tx: Transaction) {
    tx.verify().unwrap();
    let raw = [&[1][..], tx.signatures[0].as_ref(), &tx.message_data()].concat();
    assert!(raw.len() <= 1232, "legacy packet {}", raw.len());
    println!("@post {}", hex(&raw));
    assert_eq!(read(), "ok");
}
fn submit(signer: &Keypair, ixs: &[Instruction]) {
    use solana_compute_budget_interface::ComputeBudgetInstruction;
    let mut ops = vec![ComputeBudgetInstruction::set_compute_unit_limit(1_400_000)];
    ops.extend_from_slice(ixs);
    let mut tx = Transaction::new_with_payer(&ops, Some(&signer.pubkey()));
    tx.message.recent_blockhash = blockhash();
    tx.signatures[0] = signer.sign_message(&tx.message_data());
    post(tx);
}
fn wallet_reply(vault: RowVault, expected: &[bool]) -> String {
    let mut hits = Vec::new();
    loop {
        let s = read();
        let Some(nf) = s.strip_prefix('?') else {
            assert_eq!(hits, expected);
            return s;
        };
        let spent = account(vault.spent_marker(&decode(nf).try_into().unwrap())).is_some();
        hits.push(spent);
        println!("@spent {}", u8::from(spent));
    }
}

#[test]
#[ignore = "private single-validator harness in scripts/agave_wallet.py"]
fn bank() {
    let payer = Keypair::new();
    let writer = Keypair::new();
    let closer = Keypair::new();
    let sponsor = payer.pubkey();
    println!("@mint {}", sponsor);
    let vault = RowVault {
        verifier: Address::from(bytes::<32>()),
        genesis: bytes(),
        schedule: Schedule::Everyday80,
    };
    let program = vault.verifier;
    // Local, legacy transport. The 983 byte payload fills exactly
    // 1,232 signed bytes, with 1 init and at most 99 writes. Price
    // every actor before the origin funds an order. No retries here.
    const CHUNK: usize = 983;
    const NET: u64 = 11_000_000;
    const FEE: u64 = 2_700_000;
    const CAPITAL: u16 = 200;
    const UPLOAD: u16 = 2_000;
    const MAX_TURNS: usize = 36;
    let marker_rent: u64 = read().parse().unwrap();
    let writes = (MAX_PROOF + STATEMENT).div_ceil(CHUNK);
    let costs = [
        2 * 5000,
        (1 + writes as u64) * 5000,
        MAX_TURNS as u64 * 5000 + marker_rent * 2,
    ];
    assert!(exit_range(200, 600, costs, 13_000_000, NET).is_none());
    assert!(exit_range(CAPITAL, UPLOAD, costs, NET + FEE, NET)
        .unwrap()
        .contains(&FEE));
    let recovery = std::env::var("AGAVE_RECOVERY").ok();
    if recovery.is_some() {
        recovery::admit(marker_rent, writes as u64 + 1, MAX_TURNS as u64);
    }
    println!("@scope {}", hex(&vault.scope()));
    let issued = decode(&read());
    let invoice = &issued[..169];
    let amount = u64::from_le_bytes(invoice[41..49].try_into().unwrap());
    assert_eq!(amount, NET + FEE);
    println!("@invoice {}", hex(invoice));
    let id = bytes::<32>();
    let marker = Address::find_program_address(&[b"JSP2REV1", &id], &program).0;
    println!("@marker {}", hex(marker.as_ref()));
    let t = Terms::decode(&bytes::<376>()).unwrap();
    assert_eq!(id, t.intent_id());
    let payee = bytes::<20>();
    let first = if account(vault.address()).is_some() {
        vault.snapshot(8, account).unwrap().next()
    } else {
        0
    };
    let ix = vault
        .fill_order(sponsor, first, &t, invoice, payee)
        .unwrap();
    submit(&payer, &[ix]);
    let outcome = vault.read_outcome(&t, account).unwrap();
    assert_eq!(outcome.payer, sponsor.to_bytes());
    assert_eq!(outcome.payee, payee);
    let record = [
        program.as_ref(),
        &vault.genesis,
        marker.as_ref(),
        &outcome.encode(),
    ]
    .concat();
    println!(
        "@filled {} {} {}",
        hex(&record),
        vault.address(),
        vault.record(first)
    );
    assert_eq!(read(), "paid");
    println!("@destination");
    let recipient = Address::from(bytes::<32>());
    let onward = Address::from(bytes::<32>());
    assert!(account(recipient).is_none() && account(onward).is_none());
    let snapshot = vault.snapshot(8, account).unwrap();
    let (index, capsule) = snapshot.capsules.last().expect("missing capsule");
    assert_eq!(*index, first);
    let writer_key = if recovery.is_some() {
        println!("@writer");
        read().parse().unwrap()
    } else {
        writer.pubkey()
    };
    let fee = RowFeeQuote {
        sponsor,
        writer: writer_key,
        total: FEE,
        capital_bps: CAPITAL,
        upload_bps: UPLOAD,
    };
    let quote = RowExitQuote {
        recipient,
        gross: amount,
        fee,
    };
    let hints = [&index.to_le_bytes()[..], capsule].concat();
    println!(
        "@withdraw {FEE} - - - {} {} {} {} {} {} {} {CAPITAL} {UPLOAD} {}",
        hex(recipient.as_ref()),
        hex(&snapshot.root),
        hex(&snapshot.leaves),
        hex(&hints),
        hex(program.as_ref()),
        hex(sponsor.as_ref()),
        hex(writer_key.as_ref()),
        quote.net().unwrap()
    );
    let proof = decode(&wallet_reply(vault, &[false, false]));
    let public: &[u8; 352] = proof[..352].try_into().unwrap();
    let stmt = v::statement(public, proof[352..384].try_into().unwrap());
    println!("@slot");
    let slot: u64 = read().parse().unwrap();
    let partial = matches!(recovery.as_deref(), Some("partial" | "last"));
    let stage = RowStage::new(program, writer_key, vault.schedule, &stmt)
        .unwrap()
        .leased(
            sponsor,
            slot + match recovery.as_deref() {
                Some("partial") if std::env::var_os("AGAVE_DETACH").is_some() => 150,
                Some("partial") => 24,
                Some("last") => 130,
                Some("detached") => 210,
                _ => 2000,
            },
        );
    quote.check(&stage, &stmt).unwrap();
    let lease = stage.lease.unwrap();
    let size = size(STATEMENT + proof.len() - 384).unwrap() + LEASE_HEADER - HEADER;
    println!("@rent {size}");
    let line: u64 = read().parse().unwrap();
    assert!((1..=2_500_000_000).contains(&line));
    let reserve = lease.reserve(program, writer_key);
    let turns = if recovery.is_some() {
        let count = recovery::drive(
            &payer,
            vault,
            stage,
            quote,
            line,
            &stmt,
            &proof[384..],
            marker_rent,
            partial,
        );
        if std::env::var_os("AGAVE_DETACH").is_some() {
            println!("@detached {} {}", recipient, onward);
            return;
        }
        assert!(account(reserve).is_none());
        assert_eq!(vault.read_outcome(&t, account).unwrap(), outcome);
        if partial {
            println!("@cleaned");
            assert_eq!(wallet_reply(vault, &[false, false]), "done");
            return;
        }
        count
    } else {
        assert!(account(reserve).is_none());
        submit(
            &payer,
            &[
                transfer(&sponsor, &writer.pubkey(), 10_000_000),
                transfer(&sponsor, &closer.pubkey(), 10_000_000),
                lease.fund(program, writer.pubkey(), line),
            ],
        );
        let packets = stage.packets(&stmt, &proof[384..], false).unwrap();
        let mut it = packets.into_iter().flatten();
        submit(&writer, &[it.next().unwrap()]);
        // Legacy packets get one contiguous write each. A nonempty write
        // already grows the stage, so empty v1 growth cranks are redundant.
        // Rechunk the whole payload, not each pre-existing v1 page.
        let template = it.find(|ix| ix.data[0] == WRITE).unwrap();
        let payload = [&stmt[..], &proof[384..]].concat();
        for (page, b) in payload.chunks(CHUNK).enumerate() {
            let offset = u32::try_from(page * CHUNK).unwrap();
            let data = [&[WRITE][..], &offset.to_le_bytes(), b].concat();
            submit(
                &writer,
                &[Instruction {
                    data,
                    ..template.clone()
                }],
            );
        }
        let mut turns = 0;
        while let Some((owner, data)) = account(stage.address) {
            let packet = quote
                .next_packet(
                    &vault,
                    &stage,
                    owner,
                    &data,
                    closer.pubkey(),
                    snapshot.first,
                    snapshot.next(),
                )
                .unwrap();
            assert!(turns < MAX_TURNS);
            submit(&closer, &packet);
            turns += 1;
        }
        assert_eq!(vault.read_outcome(&t, account).unwrap(), outcome);
        println!("@recall {reserve} {} {}", writer.pubkey(), closer.pubkey());
        assert_eq!(read(), "ok");
        submit(&payer, &[lease.reclaim(program, writer.pubkey(), true)]);
        assert!(account(reserve).is_none());
        turns
    };
    println!(
        "@net {} {} {} {}",
        recipient,
        onward,
        proof.len() - 384,
        turns
    );
    let mut tx = Transaction::new_with_payer(
        &[transfer(&recipient, &onward, 1_000_000)],
        Some(&recipient),
    );
    tx.message.recent_blockhash = blockhash();
    println!("@onward {}", hex(tx.message.recent_blockhash.as_ref()));
    tx.signatures[0] = bytes::<64>().into();
    post(tx);
    println!("@withdrawn");
    assert_eq!(wallet_reply(vault, &[true]), "done");
}

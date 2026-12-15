//! Standby solver. The selected service disappears after endorsing,
//! before committing any liquidity. Only the order and deposit are public.
use super::*;
use dreggference_sdk::payment_intent::{
    solver::{Liquidity, SolverPolicy},
    Error,
};

pub(super) fn execute(
    vm: &mut LiteSVM,
    vault: RowVault,
    terms: &Terms,
    invoice: &[u8],
    endorsed: [u8; 20],
    fill: bool,
) {
    println!(
        "@query {} {} {} {}",
        hex(&terms.intent_id()),
        hex(&vault.scope()),
        hex(vault.verifier.as_ref()),
        hex(&vault.genesis)
    );
    let rate: u64 = read().parse().unwrap();
    let quote: u64 = read().parse().unwrap();
    let gross: u64 = read().parse().unwrap();
    // Bound the full SOL debit even if this solver must open the pool.
    let policy = SolverPolicy {
        origin: origin(),
        wrapper: bytes(),
        payout: bytes(),
        principal_wei: u128::from(gross) * u128::from(rate),
        fee_wei: quote,
        deposit_lamports: gross,
        max_debit_lamports: gross.checked_add(quote / rate).unwrap(),
    };
    let payout = policy.payout;
    assert_ne!(payout, endorsed);
    let funding = ReverseObservation {
        origin: policy.origin,
        adapter: policy.wrapper,
        intent: bytes(),
        escrow: &bytes::<320>(),
        deadline: read().parse().unwrap(),
        pin: bytes(),
        timestamp: read().parse().unwrap(),
    };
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
    let expire_ix = vault.expire_order(closer.pubkey(), terms).unwrap();
    let expiry = terms.expiry_timestamp;
    at(vm, expiry);
    let bank = Liquidity {
        payer: solver.pubkey(),
        balance: vm.get_balance(&solver.pubkey()).unwrap(),
        first,
        outcome_exists: vm.get_account(&pda).is_some(),
        timestamp: vm.get_sysvar::<Clock>().unix_timestamp.try_into().unwrap(),
        fee: 5000,
    };
    // Willow independently endorses the same order. No new maker approval
    // or funding. Only its SOL payer can sign this exact packet.
    let admitted =
        routes::with_backup_route(terms, policy.fee_wei, funding.timestamp, payout, |route| {
            let admit = |p: SolverPolicy, f: ReverseObservation<'_>, b| {
                p.admit(route, vault, invoice, f, b, |len| {
                    vm.minimum_balance_for_rent_exemption(len)
                })
            };
            let origin_error = |f: ReverseObservation<'_>| admit(policy, f, bank).err();
            let mut wrong = funding;
            wrong.adapter[0] ^= 1;
            assert!(matches!(origin_error(wrong), Some(Error::WrongOrigin)));
            wrong = funding;
            wrong.pin[0] ^= 1;
            assert!(matches!(origin_error(wrong), Some(Error::WrongEscrow)));
            wrong = funding;
            wrong.intent[0] ^= 1;
            assert!(matches!(origin_error(wrong), Some(Error::WrongEscrow)));
            for i in [12, 95, 319] {
                let mut escrow = funding.escrow.to_vec();
                escrow[i] ^= 1;
                let wrong = ReverseObservation {
                    escrow: &escrow,
                    ..funding
                };
                assert!(matches!(origin_error(wrong), Some(Error::WrongEscrow)));
            }
            let admitted = admit(policy, funding, bank).unwrap();
            let short = admitted.debit_lamports() - 1;
            let mut other = policy;
            other.payout = endorsed;
            assert!(matches!(
                admit(other, funding, bank),
                Err(Error::WrongRoute)
            ));
            let mut underpaid = policy;
            underpaid.principal_wei -= 1;
            let mut overpriced = policy;
            overpriced.deposit_lamports += 1;
            let mut limited = policy;
            limited.max_debit_lamports = short;
            for p in [underpaid, overpriced, limited] {
                assert!(matches!(admit(p, funding, bank), Err(Error::OverBudget)));
            }
            let mut unavailable = bank;
            unavailable.outcome_exists = true;
            assert!(matches!(
                admit(policy, funding, unavailable),
                Err(Error::Conflict)
            ));
            unavailable = bank;
            unavailable.timestamp += 1;
            assert!(matches!(
                admit(policy, funding, unavailable),
                Err(Error::OutsideWindow)
            ));
            unavailable = bank;
            unavailable.balance = short;
            assert!(matches!(
                admit(policy, funding, unavailable),
                Err(Error::OverBudget)
            ));
            assert!(admit(policy, funding, bank)
                .unwrap()
                .sign(&closer, vm.latest_blockhash())
                .is_err());
            let absent = solana_signer::null_signer::NullSigner::new(&solver.pubkey());
            assert!(admit(policy, funding, bank)
                .unwrap()
                .sign(&absent, vm.latest_blockhash())
                .is_err());
            admitted
        });
    let fill_ix = admitted.instruction().clone();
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

    vm.expire_blockhash();
    let expected = admitted.debit_lamports();
    let (payer, tx, kind, paid, payer_id) = if fill {
        (
            &solver,
            admitted.sign(&solver, vm.latest_blockhash()).unwrap(),
            FILLED,
            amount,
            payout,
        )
    } else {
        at(vm, expiry + 1);
        refused(vm, &solver, &fill_ix);
        let tx = build_zk_tx_v1(
            &[expire_ix.clone()],
            &closer.pubkey(),
            &[&closer],
            vm.latest_blockhash(),
            Some(1_400_000),
        )
        .unwrap();
        (&closer, tx, EXPIRED, 0, [0; 20])
    };
    assert_eq!(tx.verify_with_results(), vec![true]);
    let signature = tx.signatures[0];
    let packet = tx.message.serialize().len() + 64;
    assert!(packet <= 4096);
    let before = vm.get_balance(&payer.pubkey()).unwrap();
    let meta = vm.send_transaction(tx).unwrap();
    assert_eq!(meta.signature, signature);
    assert_eq!(meta.fee, bank.fee);
    let debit = before - vm.get_balance(&payer.pubkey()).unwrap();
    if fill {
        assert_eq!(expected, debit);
    }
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
    assert_eq!(debit, paid + durable + meta.fee);
    let backing_before = pool_before.map_or(0, |a| a.lamports);
    let added_rent = if fill && first == 0 {
        rent(vault.address())
    } else {
        0
    };
    assert_eq!(
        vm.get_balance(&vault.address()).unwrap_or(0),
        backing_before + added_rent + paid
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
    eprintln!(
        "destination kind={kind} deposit={paid} rent={durable} fee={} bytes={packet} cu={}",
        meta.fee, meta.compute_units_consumed
    );
    println!(
        "@debit {} {} {} {signature} {paid} {durable} {} {debit} {} {}",
        hex(&outcome.payer),
        hex(&outcome.payee),
        hex(solver.pubkey().as_ref()),
        meta.fee,
        policy.principal_wei,
        policy.fee_wei
    );
}

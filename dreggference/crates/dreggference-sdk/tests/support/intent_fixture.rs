// SPDX-License-Identifier: AGPL-3.0-or-later
//! The payer's book from approval to the order's end, reopened by a new
//! process at each step.
use super::routes;
use dreggference_sdk::{
    capability_directory::ApprovedRoute,
    dreggfi_router::ChainDomain,
    named_recipient::ApprovedInvoice,
    payment_intent::{
        AuthorizedPayment, BankRead, Error, EscrowRead, PaymentBook, PaymentLimits, ReverseAction,
    },
    vault_order::{Outcome, OrderVault, EXPIRED, FILLED},
};
use dreggference_wire::interchain::{CrossChainCoReceiptTerms as Terms, EscrowLifecycle};
use panzk_zkvm::{
    captp_vat::MembraneRegistry,
    lair::interchain::{REFUNDED_TO_MAKER, SCHEMA_ESCROW_OUTCOME_V1, SETTLED_TO_SOLVER},
};
use solana_address::Address;
use std::{
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};
use zeroize::Zeroizing;

/// The fixture passes only an independent book unlock on the payer pipe.
/// Production wallets retain the guard separately from ordinary wallet data.
pub struct Wallet {
    pub root: PathBuf,
    key: Zeroizing<[u8; 32]>,
}

impl Wallet {
    pub fn new(root: PathBuf, key: [u8; 32]) -> Self {
        let wallet = Self::reopen(root, key);
        fs::create_dir(wallet.root.join("records")).unwrap();
        fs::create_dir(wallet.root.join("guard")).unwrap();
        PaymentBook::initialize(
            wallet.root.join("records"),
            wallet.root.join("guard"),
            &wallet.key,
        )
        .unwrap();
        wallet
    }

    pub fn reopen(root: PathBuf, key: [u8; 32]) -> Self {
        Self {
            root,
            key: Zeroizing::new(key),
        }
    }

    pub fn open(&self) -> PaymentBook {
        PaymentBook::open(
            self.root.join("records"),
            self.root.join("guard"),
            &self.key,
        )
        .unwrap()
    }
}

#[path = "../../support/observer.rs"]
mod observer;

pub fn approve(
    dir: &Wallet,
    invoice: &ApprovedInvoice,
    route: &ApprovedRoute<'_>,
    limits: &PaymentLimits,
    terms: &Terms,
    now: u64,
) -> AuthorizedPayment {
    let id = invoice.id();
    let book = dir.open();
    assert!(book.lookup(id).unwrap().is_none());
    let try_order = |t: Terms| book.authorize(invoice, route, limits, &t, now);
    let try_policy = |l: PaymentLimits| book.authorize(invoice, route, &l, terms, now);
    let mut altered = *terms;
    altered.receive_precommit[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongInvoice)));
    altered = *terms;
    altered.buy_asset[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongInvoice)));
    altered = *terms;
    altered.target_chain_scope[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongInvoice)));
    altered = *terms;
    altered.target_proceeds_cm[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongInvoice)));
    altered = *terms;
    altered.min_buy_amount += 1;
    assert!(matches!(try_order(altered), Err(Error::WrongInvoice)));
    altered = *terms;
    altered.owner_root[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongOrigin)));
    altered = *terms;
    altered.origin_chain_scope[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongOrigin)));
    altered = *terms;
    altered.sell_asset[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongOrigin)));
    assert!(matches!(
        try_policy(PaymentLimits {
            principal: u128::MAX,
            ..*limits
        }),
        Err(Error::OverBudget)
    ));
    assert!(matches!(
        try_policy(PaymentLimits {
            max_fee: route.fee().checked_sub(1).unwrap(),
            ..*limits
        }),
        Err(Error::OverBudget)
    ));
    assert!(matches!(
        try_policy(PaymentLimits {
            valid_from: now + 1,
            ..*limits
        }),
        Err(Error::OutsideWindow)
    ));
    assert!(matches!(
        try_policy(PaymentLimits {
            valid_until: terms.expiry_timestamp,
            ..*limits
        }),
        Err(Error::OutsideWindow)
    ));
    assert!(matches!(
        book.authorize(invoice, route, limits, terms, terms.expiry_timestamp),
        Err(Error::OutsideWindow)
    ));
    altered = *terms;
    altered.nonce[0] ^= 1;
    assert!(matches!(try_order(altered), Err(Error::WrongRoute)));
    assert!(book.lookup(id).unwrap().is_none());

    let payment = try_order(*terms).unwrap();
    assert_eq!(payment.terms(), terms);
    assert_eq!(payment.payout(), route.payout());
    assert_eq!(payment.recipient_pin(), invoice.pin());
    assert_eq!(payment.fee(), route.fee());
    assert_eq!(payment.terminal(), None);
    let empty = read_word(limits, terms, 0);
    assert!(book.can_fund(&payment, empty, now).unwrap());
    assert!(!book.can_fund(&payment, empty, terms.expiry_timestamp).unwrap());
    let mut other = empty;
    other.intent[0] ^= 1;
    assert!(matches!(
        book.can_fund(&payment, other, now),
        Err(Error::WrongOrigin)
    ));
    cold_read(dir, &payment);
    let reopened = dir.open();
    assert_eq!(
        reopened
            .authorize(invoice, route, limits, terms, now)
            .unwrap(),
        payment
    );

    // This is a second valid, freshly endorsed order. Either contract would
    // accept a fresh id. Only the wallet can detect the repeated invoice.
    let mut payout = route.payout();
    payout[0] ^= 1;
    assert_ne!(altered.intent_id(), terms.intent_id());
    routes::with_backup_route(&altered, route.fee(), now, payout, |backup| {
        assert!(backup.matches(&altered));
        assert_ne!(route.pin(), backup.pin());
        assert!(matches!(
            reopened.authorize(invoice, backup, limits, &altered, now),
            Err(Error::Conflict)
        ));
    });
    assert_eq!(reopened.lookup(id).unwrap(), Some(payment.clone()));
    payment
}

/// Run a new wallet process with only an existing directory and invoice ID.
fn cold_read(dir: &Wallet, payment: &AuthorizedPayment) {
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--ignored",
            "intent_fixture::reopen_authorized_payment",
            "--nocapture",
        ])
        .env("DRG_TEST_PAYMENT_BOOK", &dir.root)
        .env(
            "DRG_TEST_PAYMENT_ID",
            Address::new_from_array(payment.invoice()).to_string(),
        )
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&*dir.key).unwrap();
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        out.status.success(),
        "{stdout} {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains(&format!(
            "recovered {} {:?}",
            Address::new_from_array(payment.terms().intent_id()),
            payment.terminal()
        )),
        "{stdout}"
    );
}

#[test]
#[ignore = "child process opened by the payment test"]
fn reopen_authorized_payment() {
    let Some(dir) = std::env::var_os("DRG_TEST_PAYMENT_BOOK") else {
        return;
    };
    let id: Address = std::env::var("DRG_TEST_PAYMENT_ID")
        .unwrap()
        .parse()
        .unwrap();
    use std::io::Read;
    let mut key = [0; 32];
    std::io::stdin().read_exact(&mut key).unwrap();
    let payment = Wallet::reopen(dir.into(), key)
        .open()
        .lookup(id.to_bytes())
        .unwrap()
        .unwrap();
    println!(
        "recovered {} {:?}",
        Address::new_from_array(payment.terms().intent_id()),
        payment.terminal()
    );
}

/// The escrow's word for the order, as its node returns it.
pub fn read_word(limits: &PaymentLimits, terms: &Terms, n: u8) -> EscrowRead {
    let mut word = [0; 32];
    word[31] = n;
    EscrowRead {
        origin: limits.origin,
        intent: terms.intent_id(),
        word,
    }
}

/// A funded payment to its end. Every step is of a wallet opened anew.
fn follow(dir: &Wallet, vault: OrderVault, limits: &PaymentLimits, payment: &AuthorizedPayment, filled: bool) {
    let t = payment.terms();
    let id = payment.invoice();
    let expiry = t.expiry_timestamp;
    let word = |n| read_word(limits, t, n);
    let at = |timestamp, record| BankRead { timestamp, record };
    let resume = |e, b| dir.open().resume_reverse(id, vault, e, b);
    let outcome = Outcome {
        intent_id: t.intent_id(),
        kind: if filled { FILLED } else { EXPIRED },
        timestamp: expiry + u64::from(!filled),
        payer: [3; 32],
        payee: if filled { [4; 20] } else { [0; 20] },
    };
    // Nothing funded yet, words that no order has, another escrow, another vault.
    assert!(matches!(resume(word(0), at(1, None)), Err(Error::WrongEscrow)));
    assert!(matches!(resume(word(3), at(1, None)), Err(Error::WrongEscrow)));
    let mut other = *limits;
    let ChainDomain::Evm { vault_address, .. } = &mut other.origin else { unreachable!() };
    vault_address[0] ^= 1;
    assert!(matches!(resume(read_word(&other, t, 1), at(1, None)), Err(Error::WrongOrigin)));
    let elsewhere = OrderVault { genesis: [8; 32], ..vault };
    assert!(matches!(
        dir.open().resume_reverse(id, elsewhere, word(1), at(1, None)),
        Err(Error::WrongInvoice)
    ));

    let (same, action) = resume(word(1), at(expiry, None)).unwrap();
    assert_eq!(&same, payment);
    let invoice = *dir.open().restore_invoice(vault, payment).unwrap().invoice();
    assert_eq!(action, ReverseAction::AwaitFill { invoice });
    // A later stale zero read must not have it funded again.
    assert!(!dir.open().can_fund(payment, word(0), expiry - 1).unwrap());
    assert_eq!(resume(word(1), at(expiry + 1, None)).unwrap().1, ReverseAction::Expire);

    // Records that this order cannot have.
    for bad in [
        Outcome { intent_id: [1; 32], ..outcome },
        Outcome { kind: 3, ..outcome },
        Outcome { payer: [0; 32], ..outcome },
        Outcome { timestamp: expiry + u64::from(filled), ..outcome },
        Outcome { payee: if filled { [0; 20] } else { [4; 20] }, ..outcome },
    ] {
        for n in [1, 2] {
            assert!(matches!(resume(word(n), at(expiry, Some(bad))), Err(Error::WrongRecord)));
        }
    }
    // The record is there and the escrow has not heard of it.
    let ReverseAction::Settle { escrow, calldata } = resume(word(1), at(expiry + 9, Some(outcome))).unwrap().1 else {
        panic!("a record settles")
    };
    let ChainDomain::Evm { vault_address, .. } = limits.origin else { unreachable!() };
    assert_eq!(escrow, vault_address);
    assert_eq!(calldata[18..394], t.encode());
    assert_eq!(calldata[413..445], vault.program.to_bytes());
    assert_eq!(calldata[445..477], vault.genesis);
    assert_eq!(calldata[477..509], vault.outcome(t).to_bytes());
    assert_eq!(calldata[509..], outcome.encode());
    // The escrow closed, by a record this read did not have; and by the one it had.
    assert_eq!(resume(word(2), at(expiry + 9, None)).unwrap().1, ReverseAction::ReadRecord);
    cold_read(dir, payment);
    let (ended, action) = resume(word(2), at(expiry + 9, Some(outcome))).unwrap();
    let (want, status) = if filled {
        (ReverseAction::Paid, EscrowLifecycle::SettledToSolver)
    } else {
        (ReverseAction::Refunded, EscrowLifecycle::RefundedToMaker)
    };
    assert_eq!((action, ended.terminal()), (want, Some(status)));
    cold_read(dir, &ended);
    watch(dir, limits, &ended, &outcome, filled);
    // It stays so: with no record read, against an older word, against the other ending.
    assert_eq!(resume(word(2), at(1, None)).unwrap().0, ended);
    for n in [0, 1] {
        assert!(matches!(resume(word(n), at(1, None)), Err(Error::Conflict)));
    }
    let turned = Outcome {
        kind: if filled { EXPIRED } else { FILLED },
        timestamp: expiry + u64::from(filled),
        payee: if filled { [0; 20] } else { [4; 20] },
        ..outcome
    };
    assert!(matches!(resume(word(2), at(1, Some(turned))), Err(Error::Conflict)));
    assert!(!dir.open().can_fund(&ended, word(0), expiry - 1).unwrap());
}

/// A Lair that watches the escrow hears of its end once.
fn watch(dir: &Wallet, limits: &PaymentLimits, payment: &AuthorizedPayment, outcome: &Outcome, filled: bool) {
    let t = payment.terms();
    let registry = MembraneRegistry::new();
    let mut lair = observer::observer(10);
    let result = dir
        .open()
        .observe_escrow(payment.invoice(), read_word(limits, t, 2), Some(outcome))
        .unwrap();
    let mut open = result.clone();
    open.escrows.insert(t.intent_id(), (*t, EscrowLifecycle::Open));
    let watch = lair
        .watch_escrow(&open, t.intent_id(), &registry, [9; 50], vec![], 10, 30, [1; 4])
        .unwrap();
    assert!(lair.poll_escrow(watch, &open, &registry, 11, [2; 4]).unwrap().is_none());
    let value = lair.poll_escrow(watch, &result, &registry, 12, [3; 4]).unwrap().unwrap();
    assert_eq!(value.scalar_value, if filled { SETTLED_TO_SOLVER } else { REFUNDED_TO_MAKER });
    assert_eq!(value.resolved_port.schema, SCHEMA_ESCROW_OUTCOME_V1);
    assert!(lair.poll_escrow(watch, &result, &registry, 13, [4; 4]).is_err());
}

/// An order for `invoice` under `limits`, which any solver may fill.
pub fn terms(vault: OrderVault, invoice: &ApprovedInvoice, limits: &PaymentLimits) -> Terms {
    let mut owner_root = [0; 32];
    owner_root[12..].copy_from_slice(&limits.maker);
    Terms {
        origin_chain_scope: limits.origin.pool_scope(),
        target_chain_scope: vault.scope(),
        origin_nullifier: [1; 32],
        sell_asset: limits.asset,
        sell_amount: limits.principal + u128::from(limits.max_fee),
        buy_asset: invoice.asset(),
        min_buy_amount: invoice.amount().into(),
        receive_precommit: invoice.invoice_pin(),
        owner_root,
        target_proceeds_cm: invoice.invoice_pin(),
        expiry_timestamp: 100,
        drglink_bus_commit48: [10; 48],
        nonce: [11; 32],
    }
}

pub fn limits() -> PaymentLimits {
    PaymentLimits {
        origin: ChainDomain::Evm {
            chain_id: 31337,
            vault_address: [5; 20],
            pool_id: [6; 32],
        },
        maker: [7; 20],
        spine: [9; 32],
        asset: [0; 32],
        principal: 42,
        max_fee: 1,
        valid_from: 1,
        valid_until: 200,
    }
}

fn wallet() -> Wallet {
    let path = std::env::temp_dir().join(format!(
        "dww-approval-{}-{}",
        std::process::id(),
        Address::new_from_array(dreggference_sdk::dreggfi_router::draw_os_bytes().unwrap())
    ));
    fs::create_dir(&path).unwrap();
    Wallet::new(path, dreggference_sdk::dreggfi_router::draw_os_bytes().unwrap())
}

#[test]
fn an_order_is_paid_or_refunded_by_its_record() {
    let vault = super::vault();
    let invoice = super::named_fixture::example(vault, 41);
    let limits = limits();
    let terms = terms(vault, &invoice, &limits);
    for filled in [true, false] {
        let dir = wallet();
        routes::with_route(&terms, 1, 4, [21; 20], |route| {
            let payment = approve(&dir, &invoice, route, &limits, &terms, 4);
            follow(&dir, vault, &limits, &payment, filled);
        });
        fs::remove_dir_all(&dir.root).unwrap();
    }
}

/// Two distinct delegated solvers race
/// for a single named invoice from independently opened wallet instances.
#[test]
fn one_approval_under_competing_solvers() {
    use std::{sync::Barrier, thread};

    let vault = super::vault();
    let invoice = super::named_fixture::example(vault, 41);
    let id = invoice.id();
    let limits = limits();
    let offer = terms(vault, &invoice, &limits);
    let other = Terms {
        nonce: [12; 32],
        ..offer
    };
    let storage = wallet();
    let path = storage.root.clone();
    routes::with_route(&offer, 1, 4, [21; 20], |first| {
        routes::with_backup_route(&other, 1, 4, [22; 20], |second| {
            let wait = Barrier::new(2);
            let compete = |terms: &Terms, route: &ApprovedRoute<'_>| {
                let wallet = storage.open();
                wait.wait();
                wallet.authorize(&invoice, route, &limits, terms, 4)
            };
            let pair = thread::scope(|s| {
                let a = s.spawn(|| compete(&offer, first));
                let b = compete(&other, second);
                (a.join().unwrap(), b)
            });
            let winner = match pair {
                (Ok(p), Err(Error::Conflict)) | (Err(Error::Conflict), Ok(p)) => p,
                other => panic!("two writers must agree on exactly one winner: {other:?}"),
            };
            cold_read(&storage, &winner);
            let wallet = storage.open();
            assert!(wallet
                .can_fund(&winner, read_word(&limits, winner.terms(), 0), 4)
                .unwrap());
            assert_eq!(
                wallet
                    .restore_invoice(vault, &winner)
                    .unwrap()
                    .invoice(),
                invoice.invoice()
            );
            assert!(wallet
                .restore_invoice(
                    OrderVault {
                        genesis: [8; 32],
                        ..vault
                    },
                    &winner
                )
                .is_err());
            assert_eq!(wallet.lookup(id).unwrap(), Some(winner));
            let file = fs::read_dir(path.join("records"))
                .unwrap()
                .map(|f| f.unwrap().path())
                .find(|f| {
                    f.file_name()
                        .unwrap()
                        .to_str()
                        .unwrap()
                        .starts_with("payment-")
                })
                .unwrap();
            let mut bytes = fs::read(&file).unwrap();
            let last = bytes.len() - 1;
            bytes[last] ^= 1;
            fs::write(&file, &bytes).unwrap();
            assert!(matches!(wallet.lookup(id), Err(Error::Corrupt)));
            bytes[last] ^= 1;
            bytes[19] ^= 1;
            fs::write(&file, &bytes).unwrap();
            assert!(matches!(
                wallet.authorize(&invoice, first, &limits, &offer, 4),
                Err(Error::Corrupt)
            ));
            fs::write(&file, &bytes[..8]).unwrap();
            assert!(matches!(wallet.lookup(id), Err(Error::Corrupt)));
            fs::remove_file(file).unwrap();
        })
    });
    fs::remove_dir_all(path).unwrap();
}

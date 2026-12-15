//! The same authorization path is used before funding the local Osaka
//! wrapper and before accepting a signed JSP2 fill.
use super::routes;
use dreggference_sdk::{
    capability_directory::ApprovedRoute,
    named_recipient::ApprovedInvoice,
    payment_intent::{AuthorizedPayment, Error, PaymentBook, PaymentLimits},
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

#[path = "observer.rs"]
mod observer;

pub fn approve(
    dir: &Wallet,
    invoice: &ApprovedInvoice,
    route: &ApprovedRoute<'_>,
    limits: &PaymentLimits,
    terms: &Terms,
    now: u64,
) -> AuthorizedPayment {
    let id = invoice.commitment();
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
    assert!(book.can_fund(&payment, &[], now).is_err());
    assert!(!book
        .can_fund(&payment, &[0; 320], terms.expiry_timestamp)
        .unwrap());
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
            Address::new_from_array(payment.terms().target_proceeds_cm).to_string(),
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

pub fn check_funded(dir: &Wallet, payment: &AuthorizedPayment, funded: &[u8], pin: [u8; 32]) {
    let book = dir.open();
    let t = payment.terms();
    assert_eq!(
        book.lookup(t.target_proceeds_cm).unwrap().as_ref(),
        Some(payment)
    );
    let mut changed_pin = pin;
    changed_pin[31] ^= 1;
    for bad in [changed_pin, [0; 32]] {
        assert!(matches!(
            book.observe_escrow(t.target_proceeds_cm, funded, 0, bad),
            Err(Error::WrongEscrow)
        ));
    }
    for i in [12, 32, 95, 127, 128, 160, 192, 224, 271, 272, 318, 319] {
        let mut changed = funded.to_vec();
        changed[i] ^= 1;
        assert!(matches!(
            book.observe_escrow(t.target_proceeds_cm, &changed, 0, pin),
            Err(Error::WrongEscrow)
        ));
    }
    let view = book
        .observe_escrow(t.target_proceeds_cm, funded, 0, pin)
        .unwrap();
    assert_eq!(view.escrows[&t.intent_id()], (*t, EscrowLifecycle::Open));
    let reopened = dir.open();
    let now = t.expiry_timestamp - 1;
    assert!(!reopened.can_fund(payment, funded, now).unwrap());
    assert!(!reopened.can_fund(payment, &[0; 320], now).unwrap());
    cold_read(dir, payment);
}

pub fn check_refund_request(
    dir: &Wallet,
    payment: &AuthorizedPayment,
    requested: &[u8],
    deadline: u64,
    pin: [u8; 32],
) {
    let book = dir.open();
    let t = payment.terms();
    let id = t.target_proceeds_cm;
    assert!(book.observe_escrow(id, requested, 0, pin).is_err());
    let view = book.observe_escrow(id, requested, deadline, pin).unwrap();
    assert_eq!(
        view.escrows[&t.intent_id()].1,
        EscrowLifecycle::RefundRequested {
            requested_at: deadline - view.finality_grace_period,
            challenge_deadline: deadline,
        }
    );
    let registry = MembraneRegistry::new();
    let mut lair = observer::observer(10);
    let watch = lair
        .watch_escrow(
            &view,
            t.intent_id(),
            &registry,
            [9; 50],
            vec![],
            10,
            30,
            [1; 4],
        )
        .unwrap();
    assert!(lair
        .poll_escrow(watch, &view, &registry, 11, [2; 4])
        .unwrap()
        .is_none());
    cold_read(dir, payment);
}

pub fn check_uncollected(
    dir: &Wallet,
    payment: &AuthorizedPayment,
    uncollected: &[u8],
    pin: [u8; 32],
) {
    let book = dir.open();
    let id = payment.terms().target_proceeds_cm;
    assert!(matches!(
        book.observe_escrow(id, uncollected, 0, pin),
        Err(Error::AwaitingCollection)
    ));
    cold_read(dir, payment);
}

pub fn observe(
    dir: &Wallet,
    payment: &AuthorizedPayment,
    decided: &[u8],
    final_pin: [u8; 32],
    paid: bool,
) {
    let book = dir.open();
    let t = payment.terms();
    let id = t.target_proceeds_cm;
    let registry = MembraneRegistry::new();
    let mut lair = observer::observer(10);
    let result = book.observe_escrow(id, decided, 0, final_pin).unwrap();
    // Replay the watch from its pending state without feeding a stale
    // open escrow into the wallet that already recorded the result.
    let mut open = result.clone();
    open.escrows
        .insert(t.intent_id(), (*t, EscrowLifecycle::Open));
    let watch = lair
        .watch_escrow(
            &open,
            t.intent_id(),
            &registry,
            [9; 50],
            vec![],
            10,
            30,
            [1; 4],
        )
        .unwrap();
    assert!(lair
        .poll_escrow(watch, &open, &registry, 11, [2; 4])
        .unwrap()
        .is_none());
    let value = lair
        .poll_escrow(watch, &result, &registry, 12, [3; 4])
        .unwrap()
        .unwrap();
    assert_eq!(
        value.scalar_value,
        if paid {
            SETTLED_TO_SOLVER
        } else {
            REFUNDED_TO_MAKER
        }
    );
    assert_eq!(value.resolved_port.schema, SCHEMA_ESCROW_OUTCOME_V1);
    assert!(lair
        .poll_escrow(watch, &result, &registry, 13, [4; 4])
        .is_err());
    let reopened = dir.open();
    let recovered = reopened.lookup(id).unwrap().unwrap();
    assert_eq!(
        recovered.terminal(),
        Some(if paid {
            EscrowLifecycle::SettledToSolver
        } else {
            EscrowLifecycle::RefundedToMaker
        })
    );
    cold_read(dir, &recovered);
    assert!(reopened.observe_escrow(id, decided, 0, final_pin).is_ok());
    let mut funded = decided.to_vec();
    funded[319] = 1;
    assert!(matches!(
        reopened.observe_escrow(id, &funded, 0, [1; 32]),
        Err(Error::Conflict)
    ));
    let mut other = decided.to_vec();
    other[319] ^= 1;
    assert!(matches!(
        reopened.observe_escrow(id, &other, 0, final_pin),
        Err(Error::Conflict)
    ));
}

/// Run without Chrome or an SBF image. Two distinct delegated solvers race
/// for a single named invoice from independently opened wallet instances.
#[test]
fn one_approval_under_competing_solvers() {
    use dreggference_sdk::{
        dreggfi_router::ChainDomain,
        pool_tab::row::{RowVault, Schedule},
    };
    use std::{fs, sync::Barrier, thread};

    let vault = RowVault {
        verifier: Address::new_unique(),
        genesis: [4; 32],
        schedule: Schedule::Everyday80,
    };
    let invoice = super::named_fixture::example(vault, 41);
    let id = invoice.commitment();
    let limits = PaymentLimits {
        origin: ChainDomain::Evm {
            chain_id: 31337,
            vault_address: [5; 20],
            pool_id: [6; 32],
        },
        maker: [7; 20],
        wrapper: [8; 20],
        spine: [9; 32],
        grace: 10,
        asset: [0; 32],
        principal: 42,
        max_fee: 1,
        valid_from: 1,
        valid_until: 200,
    };
    let mut owner_root = [0; 32];
    owner_root[12..].copy_from_slice(&limits.maker);
    let offer = Terms {
        origin_chain_scope: limits.origin.pool_scope(),
        target_chain_scope: vault.scope(),
        origin_nullifier: [1; 32],
        sell_asset: limits.asset,
        sell_amount: 43,
        buy_asset: invoice.asset(),
        min_buy_amount: invoice.amount().into(),
        receive_precommit: invoice.invoice_pin(),
        owner_root,
        target_proceeds_cm: id,
        expiry_timestamp: 100,
        drglink_bus_commit48: [10; 48],
        nonce: [11; 32],
    };
    let other = Terms {
        nonce: [12; 32],
        ..offer
    };
    let path = std::env::temp_dir().join(format!(
        "dww-approval-{}-{}",
        std::process::id(),
        Address::new_unique()
    ));
    fs::create_dir(&path).unwrap();
    let storage = Wallet::new(
        path.clone(),
        dreggference_sdk::dreggfi_router::draw_os_bytes().unwrap(),
    );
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
            assert!(wallet.can_fund(&winner, &[0; 320], 4).unwrap());
            assert_eq!(
                wallet
                    .restore_invoice(vault, &winner)
                    .unwrap()
                    .row_invoice(),
                invoice.row_invoice()
            );
            assert!(wallet
                .restore_invoice(
                    RowVault {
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

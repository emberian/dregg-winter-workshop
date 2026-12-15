use dsig_dark_coord::dark_fba::funded::{FundedBatch, FundedOrder, FundingError, Holdings, Terms};
use dsig_dark_coord::dark_fba::{DarkFbaClearingCert, DarkFbaError, Order};

fn main() {
    let order = |buy, tick, quantity| Order {
        buy,
        tick,
        quantity,
    };
    let orders = vec![
        order(true, 7, 2),
        order(true, 5, 3),
        order(true, 5, 3),
        order(false, 2, 4),
        order(false, 3, 1),
    ];
    let verify = |fills| {
        DarkFbaClearingCert::from_cleared_book([1; 32], [2; 32], orders.clone(), fills, 3, 5, 5)
    };
    let cert = verify(vec![2, 3, 0, 4, 1]).unwrap();
    assert_eq!(cert.surplus, 18);
    assert!(matches!(
        verify(vec![2, 0, 3, 4, 1]),
        Err(DarkFbaError::MarginalPriorityViolation { slot: 2 })
    ));

    let terms = Terms {
        lot: 10,
        base: 100,
        step: 5,
    };
    let freeze =
        |locks: &[FundedOrder]| FundedBatch::freeze([1; 32], [2; 32], terms, locks).unwrap();
    let mut locks = [(0, 270), (0, 375), (0, 375), (40, 0), (10, 0)]
        .into_iter()
        .enumerate()
        .map(|(i, (goods, quote))| FundedOrder {
            order: orders[i],
            held: Holdings {
                key: [i as u8 + 1; 32],
                owner: [i as u8 + 11; 32],
                goods,
                quote,
            },
            expiry: 20,
        })
        .collect::<Vec<_>>();
    let mut batch = freeze(&locks);
    let issued = batch.settle(&cert, 19).unwrap();
    for (i, (goods, quote)) in [(20, 40), (30, 30), (0, 375), (0, 460), (0, 115)]
        .into_iter()
        .enumerate()
    {
        assert_eq!(
            issued[i],
            Holdings {
                goods,
                quote,
                ..locks[i].held
            }
        );
    }
    assert_eq!(batch.recover(0, 20), Err(FundingError::SpentOrMissing));

    // Alternative registration, starting again from the original holdings.
    // The order bytes at these two slots are identical. The locked owners differ.
    locks.swap(1, 2);
    let alternative = freeze(&locks).settle(&cert, 19).unwrap();
    assert_eq!(
        alternative[1],
        Holdings {
            goods: 30,
            quote: 30,
            ..locks[1].held
        }
    );
    assert_ne!(alternative[1].owner, issued[1].owner);
}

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
    assert_eq!(verify(vec![2, 3, 0, 4, 1]).unwrap().surplus, 18);
    assert!(matches!(
        verify(vec![2, 0, 3, 4, 1]),
        Err(DarkFbaError::MarginalPriorityViolation { slot: 2 })
    ));
}

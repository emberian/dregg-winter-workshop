//! A positive settlement with an external proof, delayed presentation,
//! lost publication acknowledgement and independent wallet recovery.
#![cfg(unix)]

#[path = "../examples/prefix_market/lab.rs"]
mod lab;

#[test]
fn signed_mandates_settle_after_wallets_and_provers_leave() {
    lab::run();
}

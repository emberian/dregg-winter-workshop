//! A LogUp pull with two source terms on different tables balanced against one multiplicity
//! column: the Lean-emitted `shared_pull_range` descriptor (`Dsig.Emit.SharedPullRange`).
//! Tables `a` (4 rows, selector `s`) and `b` (4 rows) are range-checked into the 8-row table
//! `rng.v = 0..7` through the one column `rng.m`. Each negative test changes one cell of the
//! honest witness and is named by what that change is.

mod common;

use common::{Rejected, assert_rejected_by, load, run, set};
use dsig_piop::ir::BusKind;
use dsig_piop::{PiopDescriptor, VerifyError, Witness};

const SHARED_CBOR: &[u8] = include_bytes!("../descriptors/shared_pull_range.dsig.cbor");
const SHARED_PIN: &str = "f4376c5177975ea0c37472bb85728fd03cd6a63fb425903dbe88bc226302308b";

const A_X: [u64; 4] = [1, 5, 7, 9];
const A_S: [u64; 4] = [1, 1, 1, 0];
const B_Y: [u64; 4] = [0, 5, 3, 7];
const M: [u64; 8] = [1, 1, 0, 1, 0, 2, 0, 2];

fn witness<'d>(desc: &'d PiopDescriptor, ax: &[u64; 4], s: &[u64; 4], by: &[u64; 4], m: &[u64; 8]) -> Witness<'d> {
    let mut w = Witness::new(desc);
    set(&mut w, "a", "x", ax);
    set(&mut w, "a", "s", s);
    set(&mut w, "b", "y", by);
    set(&mut w, "rng", "m", m);
    w
}

#[test]
fn shared_pull_loads_as_one_bus_of_three_terms() {
    let d = load(SHARED_CBOR, SHARED_PIN);
    assert_eq!(d.buses().len(), 1);
    let bus = &d.buses()[0];
    assert_eq!((bus.name(), bus.kind(), bus.terms().len()), ("range_3", BusKind::Logup, 3));
    let tables: Vec<&str> = bus.terms().iter().map(|t| d.tables()[t.table()].name()).collect();
    assert_eq!(tables, ["a", "b", "rng"]);
}

#[test]
fn shared_pull_accepts_the_honest_witness() {
    let d = load(SHARED_CBOR, SHARED_PIN);
    let _ = run(&witness(&d, &A_X, &A_S, &B_Y, &M)).expect("honest witness verifies and its claims discharge");
}

#[test]
fn shared_pull_rejects_source_value_absent_from_target() {
    let d = load(SHARED_CBOR, SHARED_PIN);
    assert_rejected_by(run(&witness(&d, &[1, 8, 7, 9], &A_S, &B_Y, &M)), &["range_3"]);
}

#[test]
fn shared_pull_rejects_term_from_second_table_out_of_range() {
    let d = load(SHARED_CBOR, SHARED_PIN);
    assert_rejected_by(run(&witness(&d, &A_X, &A_S, &[8, 5, 3, 7], &M)), &["range_3"]);
}

#[test]
fn shared_pull_rejects_multiplicity_off_by_one() {
    let d = load(SHARED_CBOR, SHARED_PIN);
    assert_rejected_by(run(&witness(&d, &A_X, &A_S, &B_Y, &[1, 1, 0, 1, 0, 1, 0, 2])), &["range_3"]);
    assert_rejected_by(run(&witness(&d, &A_X, &A_S, &B_Y, &[1, 1, 0, 2, 0, 2, 0, 2])), &["range_3"]);
}

#[test]
fn shared_pull_rejects_multiplicities_that_count_one_table_only() {
    let d = load(SHARED_CBOR, SHARED_PIN);
    assert_rejected_by(run(&witness(&d, &A_X, &A_S, &B_Y, &[0, 1, 0, 0, 0, 1, 0, 1])), &["range_3"]);
}

#[test]
fn shared_pull_rejects_selecting_the_out_of_range_row() {
    let d = load(SHARED_CBOR, SHARED_PIN);
    assert_rejected_by(run(&witness(&d, &A_X, &[1, 1, 1, 1], &B_Y, &M)), &["range_3"]);
}

#[test]
fn shared_pull_rejects_selector_of_two() {
    // `s = 2` on a row whose value is in range: the booleanity gate on `a` refuses it.
    let d = load(SHARED_CBOR, SHARED_PIN);
    let r = run(&witness(&d, &A_X, &[2, 1, 1, 0], &B_Y, &M));
    assert_eq!(r.unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "a".into() }));
}

//! Eval checks (`Dsig.Ir.EvalCheck`): the Lean-emitted `eval_product` descriptor states
//! `A(X) V(X) - R(X) = 0` with `A = 2 + 3X` public and `V`, `R` committed. Both the plain and the
//! hiding PIOP accept `R = A V` and refuse an `R` with one coefficient off; with the eval check
//! removed from the descriptor the same wrong `R` is accepted, so the refusal is the eval check's.

mod common;

use common::{PROTOCOL, Rejected, load, run, set};
use dsig_field::Transcript;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_piop::ir::{DCBOR_PIN_DOMAIN, canonical_dcbor_without};
use dsig_piop::{PiopDescriptor, VerifyError, Witness, ZkVerifyError, prove_zk, verify_zk_closed};

const EVAL_PRODUCT_CBOR: &[u8] = include_bytes!("../descriptors/eval_product.dsig.cbor");
const EVAL_PRODUCT_PIN: &str = "32947d222af674bab3a22bbeea8e036881aed4cace0376a1d1e2acf085387482";

fn witness<'d>(desc: &'d PiopDescriptor, r: [u64; 4]) -> Witness<'d> {
    let mut w = Witness::new(desc);
    set(&mut w, "t", "a", &[2, 3, 0, 0]);
    set(&mut w, "t", "v", &[5, 7, 0, 0]);
    set(&mut w, "t", "r", &r);
    w
}

const PRODUCT: [u64; 4] = [10, 29, 21, 0];

fn zk(w: &Witness) -> Result<(), ZkVerifyError> {
    let mut rng = XofRng::from_seed([7; 32]);
    let (proof, _) = prove_zk(w, &mut rng, &mut Transcript::new(PROTOCOL)).expect("witness complete");
    verify_zk_closed(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL))
}

#[test]
fn fixture_loads_with_its_degree() {
    let d = load(EVAL_PRODUCT_CBOR, EVAL_PRODUCT_PIN);
    assert_eq!(d.eval_checks().len(), 1);
    assert_eq!(d.eval_checks()[0].degree(), 6);
}

#[test]
fn product_is_accepted_by_both_modes() {
    let d = load(EVAL_PRODUCT_CBOR, EVAL_PRODUCT_PIN);
    run(&witness(&d, PRODUCT)).expect("plain accepts R = A V");
    zk(&witness(&d, PRODUCT)).expect("hiding accepts R = A V");
}

#[test]
fn coefficient_off_by_one_is_refused() {
    let d = load(EVAL_PRODUCT_CBOR, EVAL_PRODUCT_PIN);
    let r = [10, 29, 22, 0];
    assert!(matches!(run(&witness(&d, r)), Err(Rejected::Verify(VerifyError::EvalCheck))));
    assert_eq!(zk(&witness(&d, r)), Err(ZkVerifyError::ChannelBalance));
}

#[test]
fn coefficient_above_the_product_degree_is_refused() {
    let d = load(EVAL_PRODUCT_CBOR, EVAL_PRODUCT_PIN);
    let r = [10, 29, 21, 1];
    assert!(matches!(run(&witness(&d, r)), Err(Rejected::Verify(VerifyError::EvalCheck))));
    assert_eq!(zk(&witness(&d, r)), Err(ZkVerifyError::ChannelBalance));
}

#[test]
fn without_the_eval_check_a_wrong_product_is_accepted() {
    let bytes = canonical_dcbor_without(EVAL_PRODUCT_CBOR, &["eval:product"]).expect("one check named product");
    let mut pin = [0u8; 32];
    turboshake256(&bytes, DCBOR_PIN_DOMAIN, &mut pin);
    let d = PiopDescriptor::from_canonical_dcbor(&bytes, &pin).expect("loads without eval_checks");
    assert!(d.eval_checks().is_empty());
    run(&witness(&d, [10, 29, 22, 0])).expect("nothing constrains R");
    zk(&witness(&d, [10, 29, 22, 0])).expect("nothing constrains R");
}

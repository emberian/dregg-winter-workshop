//! Byte-level and schema checks for the Lean-emitted WOTS+C/Merkle boundary wiring.

use dsig_field::keccak::turboshake256;
use dsig_piop::dcbor;
use dsig_piop::ir::KeccakVariant;
use dsig_piop::{DescriptorError, PiopDescriptor};

const CBOR: &[u8] = include_bytes!("../descriptors/wots_merkle_wiring.dsig.cbor");
const PIN_HEX: &str = "ca5a5e1ab4c7806fcba466fc33d40e7da8c22b24d9c44f437bcb06afd5803008";

fn pin() -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&PIN_HEX[2 * i..2 * i + 2], 16).unwrap())
}

#[test]
fn canonical_bytes_pin_and_column_layout_match_lean() {
    let value = dcbor::decode(CBOR).expect("Lean descriptor is canonical dCBOR");
    let mut encoded = Vec::new();
    dcbor::encode(&value, &mut encoded);
    assert_eq!(encoded, CBOR, "Rust re-encoding differs from the Lean-emitted bytes");

    let mut computed_pin = [0u8; 32];
    turboshake256(CBOR, 0x21, &mut computed_pin);
    assert_eq!(computed_pin, pin());
    let desc = PiopDescriptor::from_canonical_dcbor(CBOR, &pin()).expect("pinned descriptor loads");
    assert_eq!(desc.pin(), &pin());

    let kin = &desc.table("kin").expect("input boundary table").1;
    let kout = &desc.table("kout").expect("output boundary table").1;
    assert_eq!(kin.log_rows(), 18);
    assert_eq!(kout.log_rows(), 18);
    let kin_names: Vec<_> = kin.columns().iter().map(|c| c.name()).collect();
    let kout_names: Vec<_> = kout.columns().iter().map(|c| c.name()).collect();
    assert_eq!(
        kin_names,
        [
            "bit", "block", "prev", "is_const", "const", "copy", "copy_src", "copy_slot", "sponge", "id",
            "slot",
        ]
    );
    assert_eq!(
        kout_names,
        ["bit", "digest", "id", "slot", "next", "next_id", "is_root", "root"]
    );
    let calls = desc.keccak_gkr_calls();
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].name(), "permute24");
    assert_eq!(calls[0].variant(), KeccakVariant::Keccak24);
    assert_eq!(calls[0].midpoint(), None);
    assert_eq!(calls[0].instances(), 128);
    let kin_index = desc.table("kin").unwrap().0;
    let kout_index = desc.table("kout").unwrap().0;
    assert_eq!(calls[0].input(), (kin_index, kin.column("bit").unwrap().0));
    assert_eq!(calls[0].output(), (kout_index, kout.column("bit").unwrap().0));
    assert_eq!(desc.buses().iter().map(|b| b.name()).collect::<Vec<_>>(), ["digest_copy", "sponge_copy"]);
}

#[test]
fn mutated_bytes_fail_before_semantic_loading() {
    let mut mutated = CBOR.to_vec();
    *mutated.last_mut().unwrap() ^= 1;
    assert_eq!(
        PiopDescriptor::from_canonical_dcbor(&mutated, &pin()).unwrap_err(),
        DescriptorError::PinMismatch
    );
}

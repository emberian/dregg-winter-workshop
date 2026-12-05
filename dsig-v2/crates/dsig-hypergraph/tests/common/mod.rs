//! Shared test helper: a pinned hypergraph with one field of its encoding edited, made by the
//! loader from re-pinned bytes (outside `open_hypergraph` a hypergraph is made only by the loader).

use dsig_field::Fp;
use dsig_field::dcbor::{self, Cbor};
use dsig_hypergraph::{OpenHypergraph, load_pinned_bundle};

/// The entry `name` of the pinned bundle `bundle`, with the array field `field` of its encoding
/// (`inputs`, `outputs`, `params`, ...) edited by `f`, loaded from a one-entry bundle under its
/// own pin.
pub fn patched(bundle: &[u8], name: &str, field: &str, f: impl FnOnce(&mut Vec<Cbor>)) -> OpenHypergraph {
    let Some(Cbor::Array(entries)) = dcbor::decode(bundle) else { panic!("a bundle") };
    let mut entry = entries
        .into_iter()
        .find(|e| matches!(e, Cbor::Array(x) if x[0] == Cbor::Text(name.as_bytes().to_vec())))
        .unwrap_or_else(|| panic!("{name} is in the bundle"));
    let Cbor::Array(pair) = &mut entry else { unreachable!() };
    let Cbor::Map(kvs) = &mut pair[1] else { panic!("an encoded hypergraph") };
    let Some((_, Cbor::Array(v))) = kvs.iter_mut().find(|(k, _)| *k == Cbor::Text(field.as_bytes().to_vec())) else {
        panic!("{field} is an array field")
    };
    f(v);
    let bytes = dcbor::encode_to_vec(&Cbor::Array(vec![entry]));
    let mut h = [0u8; 32];
    dsig_field::keccak::turboshake256(&bytes, 0x21, &mut h);
    let pin: String = h.iter().map(|b| format!("{b:02x}")).collect();
    load_pinned_bundle(&bytes, &pin).unwrap().remove(0).1
}

/// `f` for [`patched`]: add one to the field element at `k`.
pub fn bump(k: usize) -> impl FnOnce(&mut Vec<Cbor>) {
    move |v: &mut Vec<Cbor>| {
        let Cbor::Uint(c) = v[k] else { panic!("a field element") };
        v[k] = Cbor::Uint((Fp::new(c) + Fp::ONE).value());
    }
}

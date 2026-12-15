// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Experimental EVM-only note codec. No existing vault accepts it.
//! cargo run --offline --locked --profile test -j2 -p dreggference-wire --example evm_asset_note
use dreggference_wire::pool5_joinsplit_evm::{
    address_word, evm_note_preimage, evm_quad_node, pool5_js_evm_k256_slots, EVM_NODE_TAG,
    EVM_NOTE_PREIMAGE_LEN, POOL5_JS_EVM_QUARTER_WORDS,
};
use dsig_field::keccak::keccak256;

const TAG: &[u8; 7] = b"DRGEA6K";

// Preserve alignment modulo 8 of every field. Requiring a canonical address
// also leaves four zero bytes after the tag. The circuit must enforce this
// restriction even for hidden assets. Never truncate arbitrary bytes32 IDs.
fn compact(note: &[u8; EVM_NOTE_PREIMAGE_LEN]) -> Option<[u8; 135]> {
    if note[7..19] != [0; 12] {
        return None;
    }
    let mut result = [0; 135];
    result[..7].copy_from_slice(TAG);
    result[7..].copy_from_slice(&note[15..]);
    Some(result)
}

fn main() {
    let children = std::array::from_fn(|i| [i as u8; 32]);
    let mut body = EVM_NODE_TAG.to_vec();
    for child in children {
        body.extend_from_slice(&child);
    }
    assert_eq!(body.len(), 135);
    assert_eq!(evm_quad_node(&children), keccak256(&body));
    for addr in [[0; 20], [0xff; 20], std::array::from_fn(|i| i as u8)] {
        let asset = address_word(&addr);
        let v5 = evm_note_preimage(&asset, u128::MAX, &[2; 32], &[3; 32], &[4; 24]);
        let v6 = compact(&v5).unwrap();
        assert_eq!(&v6[11..31], &addr);
        assert_eq!(&v6[31..], &v5[39..]); // amount, owner, app tag and salt
        assert_ne!(keccak256(&v6), keccak256(&v5));
        for i in 7..19 {
            let mut other = v5;
            other[i] = 1;
            assert!(compact(&other).is_none());
        }
    }
    // Same ordinary wires as JSP2, with address constraints on existing words.
    // Cross-check the baseline, project the single-block layout before synthesis.
    for n in [EVM_NOTE_PREIMAGE_LEN, 135] {
        let full = 32 + 5 * (1 + n / 136);
        let short = 6;
        let live = 220 + 40 * 16 + 117 * full + 67 * short;
        if n == EVM_NOTE_PREIMAGE_LEN {
            assert_eq!(full, pool5_js_evm_k256_slots(16));
            assert_eq!(live, POOL5_JS_EVM_QUARTER_WORDS);
        }
        println!(
            "note={n} full_hash_input={} full={full} short={short} batch={} live={live}",
            32 * body.len() + 5 * n,
            (full + short).next_power_of_two()
        );
    }
}

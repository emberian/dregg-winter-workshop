//! With `dsig-field/memstat`, this isolated test binary also checks the peak
//! heap requested while decoding each header.

use dsig_binfield::{BIN_EXT_BYTES, BinPcsProof};

#[test]
fn truncated_opening_counts_are_rejected_before_reservation() {
    for field in 0..3 {
        let mut bytes = vec![0; 8 + BIN_EXT_BYTES + 12];
        bytes.extend_from_slice(&1u32.to_le_bytes()); // one opening
        bytes.resize(bytes.len() + 4 * field, 0);
        bytes.extend_from_slice(&(1u32 << 20).to_le_bytes());
        bytes.resize(1024, 0);
        dsig_field::memstat::phase("before");
        assert!(BinPcsProof::from_bytes(&bytes).is_none());
        dsig_field::memstat::phase("after");
        if dsig_field::memstat::ENABLED {
            let phases = dsig_field::memstat::take();
            assert!(phases[1].peak - phases[0].live <= bytes.len());
        }
    }
}

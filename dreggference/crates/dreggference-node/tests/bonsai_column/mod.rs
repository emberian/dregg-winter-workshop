/// Forty authenticated Bonsai fixture tiles repacked as a 5120 by 128 submatrix.
/// The registered root uses the submatrix's column-group index zero.
#[allow(dead_code)]
pub const ROOT: [u8; 32] = [
    162, 6, 226, 17, 29, 181, 167, 216, 13, 64, 121, 241, 163, 144, 171, 72, 134, 21, 217, 43, 211,
    118, 90, 106, 59, 182, 85, 181, 134, 25, 13, 200,
];
#[allow(dead_code)]
pub fn packed_weights() -> Vec<u8> {
    include_bytes!("../../../dreggference-col-dispute/tests/fixtures/bonsai_tiles.bin")
        .chunks_exact(4160)
        .flat_map(|record| record[..3712].iter().copied())
        .collect()
}

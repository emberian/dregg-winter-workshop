//! Build the full sliding-window trace of the 128-round permutation.
//! Words 132..256 are padding for the 256-word Sheetpan geometry.
pub fn witness(input: [u64; 4]) -> [u64; 256] {
    let mut trace = [0; 256];
    trace[..4].copy_from_slice(&input);
    for i in 0..128 {
        trace[i + 4] = trace[i]
            ^ (trace[i + 1] & trace[i + 2].rotate_right(17))
            ^ trace[i + 3].rotate_right(41);
    }
    trace
}

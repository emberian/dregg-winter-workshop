//! The vectors `solana-consensus-emit` writes (`SolanaLift.Consensus.Emit`, "Vector format").

/// The words a vector places, their values, and the bytes after it: little-endian `u64`s,
/// runs of `count, first word, count values` until a zero count.
pub fn placed(bytes: &[u8]) -> (Vec<usize>, Vec<u64>, &[u8]) {
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let (mut index, mut values, mut at) = (Vec::new(), Vec::new(), 0);
    loop {
        let count = word(at) as usize;
        at += 8;
        if count == 0 {
            return (index, values, &bytes[at..]);
        }
        let first = word(at) as usize;
        for k in 0..count {
            index.push(first + k);
            values.push(word(at + 8 + 8 * k));
        }
        at += 8 + 8 * count;
    }
}

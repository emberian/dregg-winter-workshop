use super::{Digest50, MmrPeaks};

impl MmrPeaks {
    /// Restore the exact peak vector of a snapshot. The set bits of `size` determine both the
    /// number and the heights of the peaks, oldest first.
    #[cfg_attr(not(feature = "full"), allow(dead_code))]
    pub(crate) fn from_snapshot_parts(size: u64, peaks: Vec<(u32, Digest50)>) -> Option<Self> {
        let expected: Vec<u32> = (0..64).rev().filter(|bit| size >> bit & 1 == 1).collect();
        (peaks.iter().map(|peak| peak.0).eq(expected.iter().copied()))
            .then_some(Self { size, peaks })
    }
}

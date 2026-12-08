// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Fixed row buckets for projections sent to untrusted workers.
//!
//! A speculative round sends `1 + accepted drafts` rows (the `blk.64` resync) and `1 + proposals`
//! rows (the trunk verify); both counts reveal how predictable the text is. Padding the row count
//! up to a bucket before encryption hides the count up to the bucket. Padding rows repeat the
//! last real row, so activation scales and limb plans are those of the real rows; their outputs
//! are dropped after decryption.

/// How a projection's row count is rounded before it is sent.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RowBucket {
    /// Send exactly the rows asked for (leaks the count).
    Exact,
    /// Round up to the next power of two (the worker learns only `ceil(log2(rows))`).
    #[default]
    PowerOfTwo,
    /// Round up to a multiple of this many rows; `spec_tokens` (`draft_k + 1`) hides every
    /// speculative round's acceptance count.
    Fixed(usize),
}

/// Rows to send for a projection of `rows` real rows under `bucket`, or `rows` itself when the
/// padded count would exceed `limit` (a session's row budget).
pub fn pad_speculative_rows_to_bucket(rows: usize, bucket: RowBucket, limit: usize) -> usize {
    if rows == 0 {
        return 0;
    }
    let padded = match bucket {
        RowBucket::Exact => rows,
        RowBucket::PowerOfTwo => rows.checked_next_power_of_two().unwrap_or(rows),
        RowBucket::Fixed(0) => rows,
        RowBucket::Fixed(b) => rows.div_ceil(b).checked_mul(b).unwrap_or(rows),
    };
    if padded > limit {
        rows
    } else {
        padded
    }
}

/// `x` (`rows x k`, row-major) extended to `padded` rows by repeating its last row.
pub fn pad_rows_repeat_last<T: Copy>(x: &[T], rows: usize, k: usize, padded: usize) -> Vec<T> {
    debug_assert_eq!(x.len(), rows * k);
    let mut out = Vec::with_capacity(padded * k);
    out.extend_from_slice(x);
    if rows > 0 {
        let last = &x[(rows - 1) * k..rows * k];
        for _ in rows..padded {
            out.extend_from_slice(last);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_acceptance_count_maps_to_one_bucket() {
        // `spec_tokens = 4`: resyncs of 1..=4 accepted rows all send 4 rows.
        for rows in 1..=4 {
            assert_eq!(pad_speculative_rows_to_bucket(rows, RowBucket::Fixed(4), 64), 4);
        }
        assert_eq!(pad_speculative_rows_to_bucket(5, RowBucket::Fixed(4), 64), 8);
        assert_eq!(pad_speculative_rows_to_bucket(3, RowBucket::PowerOfTwo, 64), 4);
        assert_eq!(pad_speculative_rows_to_bucket(3, RowBucket::Exact, 64), 3);
        assert_eq!(pad_speculative_rows_to_bucket(33, RowBucket::PowerOfTwo, 40), 33, "over budget");
        assert_eq!(pad_rows_repeat_last(&[1, 2, 3, 4], 2, 2, 3), vec![1, 2, 3, 4, 3, 4]);
    }
}

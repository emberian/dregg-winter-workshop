//! Rebuild the verifier's scale tables from an independently registered GGUF.
use super::{
    commit_fp_matrix, f16_to_exact_dyadic_i64, fp_from_i64, ScaleTables, SumcheckVerifyError,
    PTQ1_0_BLOCK_BYTES, PTQ1_0_BLOCK_ELEMS,
};
use std::sync::Arc;

impl ScaleTables {
    /// Read only the final little-endian f16 in each row-major PTQ1_0 block.
    /// The caller must separately authenticate the model and its trit commitment.
    pub fn insert_from_ptq1_0_blocks(
        &mut self,
        rows: usize,
        cols: usize,
        raw: &[u8],
    ) -> Result<[u8; 32], SumcheckVerifyError> {
        let groups = cols / PTQ1_0_BLOCK_ELEMS;
        if rows == 0
            || cols == 0
            || cols % PTQ1_0_BLOCK_ELEMS != 0
            || rows
                .checked_mul(groups)
                .and_then(|n| n.checked_mul(PTQ1_0_BLOCK_BYTES))
                != Some(raw.len())
        {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "PTQ1_0 scale table {rows} x {cols}, {} bytes",
                raw.len()
            )));
        }

        let mut scales = Vec::with_capacity(raw.len() / PTQ1_0_BLOCK_BYTES);
        for block in raw.chunks_exact(PTQ1_0_BLOCK_BYTES) {
            let bits =
                u16::from_le_bytes([block[PTQ1_0_BLOCK_BYTES - 2], block[PTQ1_0_BLOCK_BYTES - 1]]);
            scales.push(fp_from_i64(f16_to_exact_dyadic_i64(bits)?));
        }
        let commit = commit_fp_matrix(b"dww/4r-scales/v1", rows, groups, &scales);
        self.tables
            .entry(commit)
            .or_insert_with(|| Arc::new(scales));
        Ok(commit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::four_russians_sumcheck::{PackedFourRussiansTernary, ScaleTableSource};

    #[test]
    fn registered_scales_match_packed_across_rows_and_groups() {
        let bits: [u16; 10] = [
            0, 0x8000, 1, 0x83ff, 0x0400, 0x3400, 0x3c00, 0xb800, 0x7bff, 0xfbff,
        ];
        let mut raw = vec![0u8; bits.len() * PTQ1_0_BLOCK_BYTES];
        for (i, block) in raw.chunks_exact_mut(PTQ1_0_BLOCK_BYTES).enumerate() {
            block[0] = i as u8;
            block[26..].copy_from_slice(&bits[i].to_le_bytes());
        }
        let packed = PackedFourRussiansTernary::from_ptq1_0_blocks(5, 256, &raw).unwrap();
        let mut reference = ScaleTables::new();
        let expected = reference.insert_from_packed(&packed).unwrap();
        let mut tables = ScaleTables::new();
        let got = tables.insert_from_ptq1_0_blocks(5, 256, &raw).unwrap();
        assert_eq!(got, expected);
        assert_eq!(
            tables.scales_for(&got).unwrap(),
            reference.scales_for(&expected).unwrap()
        );
        raw[0] ^= 1;
        assert_eq!(tables.insert_from_ptq1_0_blocks(5, 256, &raw).unwrap(), got);
        assert_eq!(tables.len(), 1);
        assert_ne!(
            tables.insert_from_ptq1_0_blocks(10, 128, &raw).unwrap(),
            got
        );
    }

    #[test]
    fn invalid_scales_do_not_publish_partial_tables() {
        let mut tables = ScaleTables::new();
        let mut raw = [0; 2 * PTQ1_0_BLOCK_BYTES];
        for (rows, cols, size) in [
            (0, 128, 0),
            (1, 0, 0),
            (1, 257, 56),
            (1, 256, 55),
            (1, 128, 29),
            (usize::MAX, 256, 56),
            (usize::MAX, 128, 56),
        ] {
            assert!(tables
                .insert_from_ptq1_0_blocks(rows, cols, &raw[..size])
                .is_err());
        }
        for bits in [0x7c00u16, 0xfc00, 0x7e00] {
            raw[54..].copy_from_slice(&bits.to_le_bytes());
            assert!(tables.insert_from_ptq1_0_blocks(1, 256, &raw).is_err());
        }
        assert!(tables.is_empty());
    }
}

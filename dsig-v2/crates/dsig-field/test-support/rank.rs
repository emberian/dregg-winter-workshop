use dsig_field::Fp;

/// Row rank over the base field, optionally restricting the matrix to a suffix of columns.
pub fn rank(mut rows: Vec<Vec<Fp>>, start: usize) -> usize {
    let mut rank = 0;
    for col in start..rows[0].len() {
        let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][col] != Fp::ZERO) else { continue };
        rows.swap(rank, pivot);
        let (done, rest) = rows.split_at_mut(rank + 1);
        let pivot = &done[rank];
        let inv = pivot[col].inverse();
        for row in rest {
            let factor = row[col] * inv;
            for (x, &p) in row[col..].iter_mut().zip(&pivot[col..]) {
                *x -= factor * p;
            }
        }
        rank += 1;
        if rank == rows.len() {
            break;
        }
    }
    rank
}

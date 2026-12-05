//! Agent workloads over the oblivious RAM, each with a cleartext reference.
//!
//! - [`pointer_chase`]: follow a linked list `d` steps; each step's index is the previous read's output share,
//!   never opened.
//! - [`expert_fetch`]: fetch the rows of `k` experts chosen by secret indices, in one batch.

use crate::rss::{reconstruct, RssWord};
use crate::{RamBackend, RamError};

/// A linked list through all `2^n` records: record `x` is `(next(x), payload(x), ...)` (word 0 is the pointer).
pub fn linked_list_memory(n_bits: usize, w: usize, seed: u64) -> Vec<u64> {
    assert!(w >= 2);
    let n = 1usize << n_bits;
    // A random cyclic order: perm[0] -> perm[1] -> ... -> perm[n-1] -> perm[0].
    let mut perm: Vec<usize> = (0..n).collect();
    let mut s = seed;
    for i in (1..n).rev() {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = ((s >> 33) as usize) % (i + 1);
        perm.swap(i, j);
    }
    let mut mem = vec![0u64; n * w];
    for k in 0..n {
        let (x, nx) = (perm[k], perm[(k + 1) % n]);
        mem[x * w] = nx as u64;
        for j in 1..w {
            mem[x * w + j] = (x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(j as u64);
        }
    }
    mem
}

/// Cleartext reference: the records visited by `d` steps from `start` (the record read at each step).
pub fn pointer_chase_reference(mem: &[u64], w: usize, start: u64, d: usize) -> Vec<Vec<u64>> {
    let mut i = start as usize;
    (0..d)
        .map(|_| {
            let r = mem[i * w..(i + 1) * w].to_vec();
            i = r[0] as usize;
            r
        })
        .collect()
}

/// Oblivious pointer chase: the start index is shared by the client, every later index is the previous read's
/// word 0 as the parties hold it. Returns the reconstructed records (for checking) in visit order.
pub fn pointer_chase(c: &mut impl RamBackend, start: u64, d: usize) -> Result<Vec<Vec<u64>>, RamError> {
    let s = c.share_words(&[start]);
    let mut idx: [Vec<RssWord>; 3] = s;
    let mut out = Vec::with_capacity(d);
    for _ in 0..d {
        let r = c.read_batch_shared(idx)?;
        out.push(reconstruct(&[r[0][0].clone(), r[1][0].clone(), r[2][0].clone()]).map_err(|m| RamError::ReplicaMismatch { component: m.component })?);
        idx = std::array::from_fn(|j| vec![r[j][0].word(0)]);
    }
    Ok(out)
}

/// Expert table: record `e` holds expert `e`'s row of `w` words.
pub fn expert_memory(n_bits: usize, w: usize, seed: u64) -> Vec<u64> {
    (0..(1u64 << n_bits) * w as u64).map(|i| (i ^ seed).wrapping_mul(0xd129_0d4b_9f26_3e95).rotate_left(17)).collect()
}

/// Fetch the rows of the selected experts in one batch.
pub fn expert_fetch(c: &mut impl RamBackend, experts: &[u64]) -> Result<Vec<Vec<u64>>, RamError> {
    c.read_batch(experts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cluster::Cluster;
    use crate::scan::ScanConfig;

    #[test]
    fn pointer_chase_matches_reference() {
        let (n_bits, w) = (8, 3);
        let mem = linked_list_memory(n_bits, w, 5);
        let mut c = Cluster::new(n_bits, w, ScanConfig { sub_depth: 2, threads: 2 }, 6);
        c.load(&mem);
        let got = pointer_chase(&mut c, 17, 9).unwrap();
        assert_eq!(got, pointer_chase_reference(&mem, w, 17, 9));
    }

    #[test]
    fn expert_fetch_matches_reference() {
        let (n_bits, w) = (6, 16);
        let mem = expert_memory(n_bits, w, 1);
        let mut c = Cluster::new(n_bits, w, ScanConfig::default(), 2);
        c.load(&mem);
        let ex = [3u64, 63, 3, 40, 0, 12, 7, 8];
        let got = expert_fetch(&mut c, &ex).unwrap();
        for (k, &e) in ex.iter().enumerate() {
            assert_eq!(got[k], mem[e as usize * w..(e as usize + 1) * w]);
        }
    }
}

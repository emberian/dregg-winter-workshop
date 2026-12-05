use dark_ram::cluster::Cluster;
use dark_ram::scan::ScanConfig;
use dark_ram::tensor::{TensorDealer, TensorShape};
use dark_ram::RamBackend;

fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[test]
fn tensor_reads_match_cleartext_memory() {
    for &(r_bits, c_bits, w, threads) in &[(3usize, 3usize, 1usize, 1usize), (5, 4, 2, 3), (4, 6, 3, 2)] {
        let n_bits = r_bits + c_bits;
        let mut c = Cluster::new(n_bits, w, ScanConfig { sub_depth: 2, threads }, 5 + n_bits as u64);
        let plain: Vec<u64> = (0..(1u64 << n_bits) * w as u64).map(mix).collect();
        c.load(&plain);
        let shape = TensorShape { r_bits, c_bits };
        let (rows, cols) = (1u64 << r_bits, 1u64 << c_bits);
        let idx = vec![(0, 0), (rows - 1, cols - 1), (rows / 2, 1), (rows / 2, 1), (1, cols - 1)];
        let mut d = TensorDealer::new(9);
        let got = c.read_batch_tensor(shape, &idx, &mut d).unwrap();
        for (k, &(h, l)) in idx.iter().enumerate() {
            let i = (h * cols + l) as usize;
            assert_eq!(got[k], plain[i * w..(i + 1) * w], "shape {r_bits}x{c_bits} w {w} idx ({h},{l})");
        }
        // The 1D path and the tensor path interleave on the same memory and access counter.
        let one_d = c.read_batch(&[5]).unwrap();
        assert_eq!(one_d[0], plain[5 * w..6 * w]);
        let again = c.read_batch_tensor(shape, &idx[..1], &mut d).unwrap();
        assert_eq!(again[0], plain[..w]);
    }
}

#[test]
fn tensor_reads_with_dealer_free_preprocessing() {
    let (r_bits, c_bits, w) = (5usize, 4usize, 2usize);
    let n_bits = r_bits + c_bits;
    let mut c = Cluster::new(n_bits, w, ScanConfig { sub_depth: 2, threads: 2 }, 23);
    c.dealer_free = true;
    let plain: Vec<u64> = (0..(1u64 << n_bits) * w as u64).map(|i| mix(i ^ 77)).collect();
    c.load(&plain);
    let shape = TensorShape { r_bits, c_bits };
    let idx = vec![(31u64, 15u64), (0, 0), (7, 3), (7, 3)];
    let mut unused = TensorDealer::new(1);
    let got = c.read_batch_tensor(shape, &idx, &mut unused).unwrap();
    for (k, &(h, l)) in idx.iter().enumerate() {
        let i = (h * 16 + l) as usize;
        assert_eq!(got[k], plain[i * w..(i + 1) * w]);
    }
    assert_eq!(c.dealer_bytes, [0, 0, 0]);
}

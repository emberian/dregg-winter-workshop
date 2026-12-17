extern "C" {
    fn correlate_public(
        raw: *const u8,
        k: usize,
        n: usize,
        windows: *const i64,
        cols: *const *mut u64,
    ) -> f64;
}
fn gpu_stage(
    i: usize,
    line: &str,
    file: &mut File,
    cfg: &BsgsSubringConfig,
) -> (Vec<Vec<u64>>, f64) {
    let dims: Vec<usize> = line
        .split_whitespace()
        .map(|v| v.parse().unwrap())
        .collect();
    let k = dims[0];
    let n: usize = dims[1..].chunks(2).map(|p| p[1]).sum();
    assert!(matches!(k, 5120 | 6144 | 17408) && matches!(n, 5120 | 14336 | 16384 | 34816));
    assert_eq!((cfg.n, cfg.d_feat), (2048, 32));
    let mut raw = Vec::with_capacity(k * n / 128 * 28);
    for part in dims[1..].chunks_exact(2) {
        file.seek(SeekFrom::Start(part[0] as u64)).unwrap();
        let offset = raw.len();
        raw.resize(offset + part[1] * (k / 128) * 28, 0);
        file.read_exact(&mut raw[offset..]).unwrap();
    }
    let mut a = Vec::with_capacity(k / 32 * (2048 + 31));
    for b in 0..k / 32 {
        let offset = a.len();
        for v in expand_bsgs_a_block(&[19; 32], cfg, i as u64, b) {
            a.push(if v <= Q_STREAM / 2 {
                v as i64
            } else {
                v as i64 - Q_STREAM as i64
            });
        }
        for j in 0..31 {
            a.push(-a[offset + j]);
        }
    }
    let mut cols = vec![vec![0u64; 2048]; n];
    let ptrs: Vec<_> = cols.iter_mut().map(|col| col.as_mut_ptr()).collect();
    assert_eq!((a.len(), raw.len()), (k / 32 * 2079, k * n / 128 * 28));
    // SAFETY: input and output dimensions checked above. Each output
    // points to its own polynomial and the call is synchronous.
    let ms = unsafe { correlate_public(raw.as_ptr(), k, n, a.as_ptr(), ptrs.as_ptr()) };
    (cols, ms * 0.001)
}

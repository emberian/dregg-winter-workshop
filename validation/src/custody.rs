// q = 2^27 * p61 in its two CRT coordinates over odd-conductor subring C_{127}^{(7)} (deg_W = 18,
// n_Y = max(d, 256), gcd(2*n_Y, 127) = 1, N_sec >= 4,608). Zero cleartext `u` ever touches a worker.
use crate::silent::{Mesh, StepBeaver};
use crate::*;
use std::fs::{self, File};
use std::io::{self, Read};
use std::os::unix::net::UnixStream;
use std::path::Path;

pub const C127_DEG: usize = 18;

pub const C127_OMEGA_D27: [u64; C127_DEG] = [
    126_316_608, 87_730_902, 71_695_334, 75_902_779, 14_707_263, 110_258_608,
    82_760_731, 129_165_223, 38_263_933, 82_554_089, 117_212_589, 99_009_996,
    102_411_051, 39_576_250, 121_788_260, 85_436_708, 68_351_206, 23_253_477,
];
pub const C127_OMEGA_P61: [u64; C127_DEG] = [
    481_733_779_344_616_470, 903_717_472_011_722_908, 1_759_140_970_985_718_766,
    403_932_469_915_682_070, 1_594_480_613_687_092_913, 872_994_261_770_212_932,
    707_249_492_338_211_582, 2_067_414_908_805_983_290, 2_213_691_417_066_987_663,
    31_469_366_044_722_733, 1_604_706_030_035_271_666, 1_890_765_772_733_421_749,
    1_199_772_856_093_687_105, 1_828_929_575_790_201_800, 156_289_158_610_186_157,
    807_650_598_584_254_674, 578_164_438_530_007_266, 1_488_354_313_989_925_976,
];
pub const C127_W0_D27: [u64; C127_DEG] = [
    37_395_938, 57_202_854, 56_289_349, 45_694_244, 123_337_779, 31_802_845,
    114_522_013, 111_486_047, 50_544_862, 107_859_129, 119_788_111, 35_367_775,
    32_164_148, 44_271_160, 122_781_225, 64_871_956, 118_405_024, 68_392_822,
];
pub const C127_W0_P61: [u64; C127_DEG] = [
    864_443_338_171_318_518, 2_185_121_137_605_343_217, 1_083_990_389_608_059_121,
    206_725_751_750_841_390, 1_228_592_476_872_444_284, 70_826_970_741_784_738,
    1_290_677_239_150_543_363, 67_505_118_143_990_871, 204_453_456_806_776_517,
    1_977_790_656_678_100_001, 2_064_539_942_984_036_642, 1_373_257_181_521_563_802,
    176_963_414_465_562_501, 1_698_812_892_938_685_387, 1_848_609_075_911_524_566,
    1_958_000_543_893_077_898, 1_532_959_414_265_797_213, 757_188_494_828_457_693,
];

pub const BIAS51: u64 = 1u64 << 51;
pub const MASK43: u64 = (1u64 << 43) - 1;

#[inline]
pub fn ny_for(d: usize) -> usize {
    d.max(256).next_power_of_two()
}

#[inline]
pub fn nsec_for(d: usize) -> usize {
    C127_DEG * ny_for(d)
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Q(pub u64, pub u64);
impl Q {
    #[inline(always)]
    pub fn small(x: i64) -> Self {
        Self(x as u64 & LOW, x.rem_euclid(P as i64) as u64)
    }
    #[inline(always)]
    pub fn rand(r: &mut Entropy) -> Self {
        Self(r.word() & LOW, r.field())
    }
    #[inline(always)]
    pub fn plus(self, b: Self) -> Self {
        Self((self.0 + b.0) & LOW, add(self.1, b.1))
    }
    #[inline(always)]
    pub fn minus(self, b: Self) -> Self {
        Self(self.0.wrapping_sub(b.0) & LOW, sub(self.1, b.1))
    }
    #[inline(always)]
    pub fn times(self, b: Self) -> Self {
        Self(self.0.wrapping_mul(b.0) & LOW, mul(self.1, b.1))
    }
    #[inline(always)]
    pub fn words(self) -> [u64; 2] {
        [self.0, self.1]
    }
}

/// Lazy 64-MAC dot product over `Z_{2^27 * p61}`.
#[inline]
pub fn dot_q(a: &[Q], b: &[Q]) -> Q {
    assert_eq!(a.len(), b.len());
    let mut acc_d = 0u64;
    let mut total_p = 0u64;
    let mut idx = 0;
    let n = a.len();
    while idx + 64 <= n {
        let mut acc_p = 0u128;
        for k in 0..64 {
            let x = a[idx + k];
            let y = b[idx + k];
            acc_d = acc_d.wrapping_add(x.0.wrapping_mul(y.0));
            acc_p += (x.1 as u128) * (y.1 as u128);
        }
        total_p = add(total_p, reduce_p61_u128(acc_p));
        idx += 64;
    }
    if idx < n {
        let mut acc_p = 0u128;
        for (&x, &y) in a[idx..].iter().zip(&b[idx..]) {
            acc_d = acc_d.wrapping_add(x.0.wrapping_mul(y.0));
            acc_p += (x.1 as u128) * (y.1 as u128);
        }
        total_p = add(total_p, reduce_p61_u128(acc_p));
    }
    Q(acc_d & LOW, total_p)
}

/// Negacyclic convolution in `Z_q[Y]/(Y^{ny} + 1)` where `a` has length `ny` and `b` has length `<= ny`.
pub fn negacyclic_sparse(a: &[Q], b: &[Q]) -> Vec<Q> {
    let ny = a.len();
    assert!(b.len() <= ny);
    let mut out = vec![Q::default(); ny];
    for (j, &y) in b.iter().enumerate() {
        if y == Q::default() {
            continue;
        }
        for (i, &x) in a.iter().enumerate() {
            let k = i + j;
            let v = x.times(y);
            if k < ny {
                out[k] = out[k].plus(v);
            } else {
                out[k - ny] = out[k - ny].minus(v);
            }
        }
    }
    out
}

pub fn period_to_slots_q(per: &[Q; C127_DEG]) -> [Q; C127_DEG] {
    let mut slots = [Q::default(); C127_DEG];
    for (l, slot) in slots.iter_mut().enumerate() {
        let mut acc_d = 0u64;
        let mut acc_p = 0u128;
        for (w, &pw) in per.iter().enumerate() {
            let idx = (l + w) % C127_DEG;
            acc_d = acc_d.wrapping_add(C127_OMEGA_D27[idx].wrapping_mul(pw.0));
            acc_p += (C127_OMEGA_P61[idx] as u128) * (pw.1 as u128);
        }
        *slot = Q(acc_d & LOW, reduce_p61_u128(acc_p));
    }
    slots
}

/// Rows (connector outputs `b_l0[j]`) one client secret may encrypt. Every [`TmClientSecret::connector`] call
/// spends `d` rows; the call that would cross the cap is refused before any sampling.
///
/// Each row is an LWE sample in `nsec = 4,608` unknowns with error in `{-1, 0, 1}`, so with known queries (a
/// public prompt prefix gives them) Arora-Ge linearisation recovers `s` from `C(nsec + 3, 3) = 2^33.9` rows
/// (`validation/attacks/arora_ge_reduced.py` runs it). At `2^24` rows XL has to reach degree 20 and
/// `2^182.4` monomials (`2^365` even at `omega = 2`), while the lattice attacks use `m <= nsec` rows and are
/// unchanged. `concrete_lattice_estimator.py` charges the TM-HSS rows at this cap.
pub const TM_SECRET_ROW_CAP: u64 = 1 << 24;

/// The connector call that would take a client secret past [`TM_SECRET_ROW_CAP`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowCapExceeded {
    pub requested: u64,
    pub used: u64,
    pub cap: u64,
}

impl std::fmt::Display for RowCapExceeded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "client secret row cap: {} used + {} requested > {}", self.used, self.requested, self.cap)
    }
}

impl std::error::Error for RowCapExceeded {}

impl From<RowCapExceeded> for io::Error {
    fn from(e: RowCapExceeded) -> Self {
        io::Error::new(io::ErrorKind::Other, e)
    }
}

/// Durable per-secret row ledger for [`TmClientSecret`].
///
/// Keyed by a 256-bit keyed digest of `s_conj_slots`. When backed by a directory (`file = Some`), each
/// charge locks, reads, updates, and `sync_data()`s `<dir>/tm-val-<hex>` before returning so restarts
/// and re-derived keys never reset the sample cap.
pub struct TmRowLedger {
    file: Option<std::path::PathBuf>,
    mem: std::sync::Mutex<u64>,
}

static TM_LEDGER_DIR: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();

/// Persist every [`TmClientSecret`] counter created from now on under `dir` (created if missing).
pub fn set_tm_ledger_dir(dir: &Path) -> io::Result<()> {
    fs::create_dir_all(dir)?;
    let dir = dir.canonicalize()?;
    let set = TM_LEDGER_DIR.get_or_init(|| dir.clone());
    if *set != dir {
        return Err(io::Error::other(format!("tm row ledger directory already set to {}", set.display())));
    }
    Ok(())
}

/// The directory [`set_tm_ledger_dir`] fixed, if any.
pub fn tm_ledger_dir() -> Option<&'static Path> {
    TM_LEDGER_DIR.get().map(std::path::PathBuf::as_path)
}

fn tm_secret_digest(s_conj_slots: &[Q]) -> [u8; 32] {
    // 256-bit sponge digest over 4 64-bit lanes using Sip/SplitMix-free ARX permutation (ChaCha-quarter-round
    // sponge) keyed by a fixed domain tag so identical secrets always map to the same ledger file.
    let mut st = [
        0x6a09_e667_f3bc_c908u64,
        0xbb67_ae85_84ca_a73bu64,
        0x3c6e_f372_fe94_f82bu64,
        0xa54f_f53a_5f1d_36f1u64,
        0x510e_527f_ade6_82d1u64,
        0x9b05_688c_2b3e_6c1fu64,
        0x1f83_d9ab_fb41_bd6bu64,
        0x5be0_cd19_137e_2179u64,
    ];
    let permute = |s: &mut [u64; 8]| {
        for r in 0..12u64 {
            for i in 0..4 {
                let (a, b, c, d) = (i, i + 4, (i + 1) % 4, ((i + 1) % 4) + 4);
                s[a] = s[a].wrapping_add(s[b]).wrapping_add(r ^ (i as u64));
                s[d] = (s[d] ^ s[a]).rotate_left(32);
                s[c] = s[c].wrapping_add(s[d]);
                s[b] = (s[b] ^ s[c]).rotate_left(24);
                s[a] = s[a].wrapping_add(s[b]);
                s[d] = (s[d] ^ s[a]).rotate_left(16);
                s[c] = s[c].wrapping_add(s[d]);
                s[b] = (s[b] ^ s[c]).rotate_left(63);
            }
        }
    };
    st[0] ^= s_conj_slots.len() as u64;
    permute(&mut st);
    for chunk in s_conj_slots.chunks(2) {
        st[0] ^= chunk[0].0;
        st[1] ^= chunk[0].1;
        if let Some(q1) = chunk.get(1) {
            st[2] ^= q1.0;
            st[3] ^= q1.1;
        }
        permute(&mut st);
    }
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&st[i].to_le_bytes());
    }
    out
}

impl TmRowLedger {
    fn at(dir: &Path, id: &[u8; 32]) -> Self {
        let hex: String = id.iter().map(|b| format!("{b:02x}")).collect();
        Self { file: Some(dir.join(format!("tm-val-{hex}"))), mem: std::sync::Mutex::new(0) }
    }

    fn shared_at(dir: &Path, id: &[u8; 32]) -> std::sync::Arc<Self> {
        use std::collections::HashMap;
        use std::sync::{Arc, Mutex, OnceLock};
        static MAP: OnceLock<Mutex<HashMap<(std::path::PathBuf, [u8; 32]), Arc<TmRowLedger>>>> = OnceLock::new();
        let key_dir = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
        let mut map = MAP.get_or_init(Default::default).lock().expect("tm row ledger map poisoned");
        map.entry((key_dir.clone(), *id))
            .or_insert_with(|| Arc::new(Self::at(&key_dir, id)))
            .clone()
    }

    fn ephemeral_for_test(id: &[u8; 32]) -> std::sync::Arc<Self> {
        use std::collections::HashMap;
        use std::sync::{Arc, Mutex, OnceLock};
        static MAP: OnceLock<Mutex<HashMap<[u8; 32], Arc<TmRowLedger>>>> = OnceLock::new();
        let mut map = MAP.get_or_init(Default::default).lock().expect("tm row ledger map poisoned");
        map.entry(*id)
            .or_insert_with(|| Arc::new(Self { file: None, mem: Mutex::new(0) }))
            .clone()
    }

    fn is_durable(&self) -> bool {
        self.file.is_some()
    }

    fn read_count(f: &mut File, path: &Path) -> u64 {
        let mut buf = Vec::with_capacity(8);
        f.read_to_end(&mut buf).unwrap_or_else(|e| panic!("tm row ledger {}: read: {e}", path.display()));
        match buf.len() {
            0 => 0,
            8 => u64::from_le_bytes(buf.try_into().unwrap()),
            n => panic!("tm row ledger {}: {n} bytes, not a count", path.display()),
        }
    }

    fn charge(&self, rows: u64, cap: u64) -> Result<u64, u64> {
        use std::io::{Seek, SeekFrom, Write};
        let mut mem = self.mem.lock().expect("tm row ledger poisoned");
        let Some(path) = &self.file else {
            let next = mem.checked_add(rows).filter(|&n| n <= cap).ok_or(*mem)?;
            *mem = next;
            return Ok(next);
        };
        let fail = |what: &str, e: io::Error| -> ! { panic!("tm row ledger {}: {what}: {e}", path.display()) };
        let mut f = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path).unwrap_or_else(|e| fail("open", e));
        f.lock().unwrap_or_else(|e| fail("lock", e));
        let used = Self::read_count(&mut f, path);
        let next = used.checked_add(rows).filter(|&n| n <= cap).ok_or(used)?;
        f.seek(SeekFrom::Start(0)).unwrap_or_else(|e| fail("seek", e));
        f.write_all(&next.to_le_bytes()).unwrap_or_else(|e| fail("write", e));
        f.sync_data().unwrap_or_else(|e| fail("sync", e));
        *mem = next;
        Ok(next)
    }

    fn used(&self) -> u64 {
        let mem = self.mem.lock().expect("tm row ledger poisoned");
        let Some(path) = &self.file else { return *mem };
        match fs::OpenOptions::new().read(true).open(path) {
            Ok(mut f) => {
                f.lock_shared().unwrap_or_else(|e| panic!("tm row ledger {}: lock: {e}", path.display()));
                Self::read_count(&mut f, path)
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => 0,
            Err(e) => panic!("tm row ledger {}: open: {e}", path.display()),
        }
    }
}

/// A client's connector secret `s_conj_slots` with the count of rows encrypted under it. The uncapped
/// encryption is private to this module, so every ciphertext a caller can produce is charged here.
pub struct TmClientSecret {
    s_conj_slots: Vec<Q>,
    d: usize,
    cap: u64,
    ledger: std::sync::Arc<TmRowLedger>,
}

impl TmClientSecret {
    /// Production constructor requiring a durable directory-backed row ledger so process restarts never
    /// reset the sample cap.
    pub fn new_durable(s_conj_slots: Vec<Q>, d: usize, dir: &Path) -> io::Result<Self> {
        fs::create_dir_all(dir)?;
        let id = tm_secret_digest(&s_conj_slots);
        let ledger = TmRowLedger::shared_at(dir, &id);
        Ok(Self { s_conj_slots, d, cap: TM_SECRET_ROW_CAP, ledger })
    }

    /// Explicitly ephemeral process-memory secret for tests and in-memory benchmarks only.
    pub fn ephemeral_for_test(s_conj_slots: Vec<Q>, d: usize) -> Self {
        let id = tm_secret_digest(&s_conj_slots);
        let ledger = TmRowLedger::ephemeral_for_test(&id);
        Self { s_conj_slots, d, cap: TM_SECRET_ROW_CAP, ledger }
    }

    fn new(s_conj_slots: Vec<Q>, d: usize) -> Self {
        let id = tm_secret_digest(&s_conj_slots);
        let ledger = match tm_ledger_dir() {
            Some(dir) => TmRowLedger::shared_at(dir, &id),
            None => TmRowLedger::ephemeral_for_test(&id),
        };
        Self { s_conj_slots, d, cap: TM_SECRET_ROW_CAP, ledger }
    }

    /// Whether this secret's row counter is backed by a locked file on disk.
    pub fn is_durable(&self) -> bool {
        self.ledger.is_durable()
    }

    pub fn rows_used(&self) -> u64 {
        self.ledger.used()
    }

    pub fn d(&self) -> usize {
        self.d
    }

    fn charge(&self) -> Result<(), RowCapExceeded> {
        let req = self.d as u64;
        self.ledger
            .charge(req, self.cap)
            .map(|_| ())
            .map_err(|used| RowCapExceeded { requested: req, used, cap: self.cap })
    }

    /// Encrypts `query` (`len == d`) and projects via `L_0`: `(b_l0[0..d], a_weighted[0..nsec])`.
    pub fn connector(&self, query: &[i64], rng: &mut Entropy) -> Result<(Vec<Q>, Vec<Q>), RowCapExceeded> {
        let (b, a, _) = self.connector_traced(query, rng)?;
        Ok((b, a))
    }

    /// [`Self::connector`] that also returns the client's readout noise `ε_j = L_0(e_j)`, `|ε_j| <= 1`.
    pub fn connector_traced(
        &self,
        query: &[i64],
        rng: &mut Entropy,
    ) -> Result<(Vec<Q>, Vec<Q>, Vec<i64>), RowCapExceeded> {
        self.charge()?;
        Ok(connector_traced(&self.s_conj_slots, self.d, query, rng))
    }
}

fn sample_subring_raw(d: usize, rng: &mut Entropy) -> (Vec<Q>, Vec<Q>) {
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    let mut s_slots = vec![Q::default(); nsec];
    for y in 0..ny {
        let per: [Q; C127_DEG] =
            std::array::from_fn(|_| Q::small((rng.word() % 3) as i64 - 1));
        let sl = period_to_slots_q(&per);
        for (l, &sl_l) in sl.iter().enumerate() {
            s_slots[l * ny + y] = sl_l;
        }
    }
    let mut s_conj = vec![Q::default(); nsec];
    for l in 0..C127_DEG {
        let base = l * ny;
        s_conj[base] = s_slots[base];
        for y in 1..ny {
            s_conj[base + y] = Q::default().minus(s_slots[base + ny - y]);
        }
    }
    (s_slots, s_conj)
}

/// Samples ternary secret `s in O_M[Y]/(Y^{ny}+1)` with a durable disk-backed row ledger in `dir`.
pub fn sample_subring_secret_durable(d: usize, dir: &Path, rng: &mut Entropy) -> io::Result<(Vec<Q>, TmClientSecret)> {
    let (s_slots, s_conj) = sample_subring_raw(d, rng);
    Ok((s_slots, TmClientSecret::new_durable(s_conj, d, dir)?))
}

/// Samples ternary secret `s in O_M[Y]/(Y^{ny}+1)`, returning `s_slots` (`nsec` `Q`s, for enrollment) and the
/// client's connector secret over `s_conj_slots`. Persists to [`tm_ledger_dir`] when configured.
pub fn sample_subring_secret(d: usize, rng: &mut Entropy) -> (Vec<Q>, TmClientSecret) {
    let (s_slots, s_conj) = sample_subring_raw(d, rng);
    (s_slots, TmClientSecret::new(s_conj, d))
}

/// Uncapped encryption of `query` (`len == d`) under `s_conj_slots` (`len == nsec`) in `O_M[Y]/(Y^{ny}+1)`,
/// projected via `L_0` weights to `(b_l0[0..d], a_weighted[0..nsec])`, with the client's effective readout
/// noise `ε_j = L_0(e_j)` for `j < d`: the `W0` projection of the period-basis noise at `Y^j`, which is minus its `η_0` coefficient (`w0_functional_reads_minus_eta0`).
fn connector_traced(
    s_conj_slots: &[Q],
    d: usize,
    query: &[i64],
    rng: &mut Entropy,
) -> (Vec<Q>, Vec<Q>, Vec<i64>) {
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    assert_eq!(s_conj_slots.len(), nsec);
    assert_eq!(query.len(), d);

    let mut a_slots = vec![Q::default(); nsec];
    let mut e_slots = vec![Q::default(); nsec];
    let mut eps = Vec::with_capacity(d);
    for y in 0..ny {
        let a_per: [Q; C127_DEG] = std::array::from_fn(|_| Q::rand(rng));
        let e_int: [i64; C127_DEG] =
            std::array::from_fn(|_| (rng.word() & 1) as i64 - (rng.word() & 1) as i64);
        if y < d {
            eps.push(-e_int[0]);
        }
        let e_per: [Q; C127_DEG] = std::array::from_fn(|w| Q::small(e_int[w]));
        let asl = period_to_slots_q(&a_per);
        let esl = period_to_slots_q(&e_per);
        for l in 0..C127_DEG {
            a_slots[l * ny + y] = asl[l];
            e_slots[l * ny + y] = esl[l];
        }
    }

    let mut b_l0 = vec![Q::default(); d];
    let mut a_weighted = Vec::with_capacity(nsec);
    for l in 0..C127_DEG {
        let base = l * ny;
        let w0 = Q(C127_W0_D27[l], C127_W0_P61[l]);
        let sa = negacyclic_sparse(&s_conj_slots[base..base + ny], &a_slots[base..base + ny]);
        for (j, dst_b) in b_l0.iter_mut().enumerate() {
            let msg = Q::small(DELTA as i64 * query[j]);
            let b_lj = msg.plus(e_slots[base + j]).minus(sa[j]);
            *dst_b = dst_b.plus(w0.times(b_lj));
        }
        for y in 0..ny {
            a_weighted.push(w0.times(a_slots[base + y]));
        }
    }
    (b_l0, a_weighted, eps)
}

/// Local single-custodian matrix contraction over `d` rows of stride `d + nsec`.
pub fn contract(matrix_rows: &[Q], d: usize, nsec: usize, b_l0: &[Q], a_weighted: &[Q]) -> Vec<Q> {
    let stride = d + nsec;
    assert_eq!(matrix_rows.len(), d * stride);
    matrix_rows
        .chunks_exact(stride)
        .map(|row| dot_q(&row[..d], b_l0).plus(dot_q(&row[d..], a_weighted)))
        .collect()
}

pub fn share_q_vec(vals: &[Q], rng: &mut Entropy) -> [Vec<Q>; 3] {
    let mut out = std::array::from_fn(|_| Vec::with_capacity(vals.len()));
    for &v in vals {
        let a = Q::rand(rng);
        let b = Q::rand(rng);
        let c = v.minus(a).minus(b);
        out[0].push(a);
        out[1].push(b);
        out[2].push(c);
    }
    out
}

#[inline]
pub fn masked(x: &[Q], pads: &[u64]) -> Vec<u64> {
    x.iter()
        .zip(pads.as_chunks::<3>().0)
        .map(|(v, c)| (v.0 + c[0]) & LOW)
        .collect()
}

#[inline]
pub fn extract(id: usize, x: &[Q], pads: &[u64], opened: &[u64], inv: u64) -> Vec<u64> {
    let public = u64::from(id == 0);
    x.iter()
        .zip(pads.as_chunks::<3>().0)
        .zip(opened)
        .map(|((v, c), &z)| {
            let bit = if z & HALF == 0 {
                c[2]
            } else {
                sub(public, c[2])
            };
            let noise = sub(add(public * (z & (HALF - 1)), mul(HALF, bit)), c[1]);
            mul(sub(v.1, noise), inv)
        })
        .collect()
}

#[inline]
pub fn lift_round1_vec(id: usize, u_sh_p61: &[u64], lift_pads: &[u64]) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let mut y_adj = Vec::with_capacity(u_sh_p61.len());
    let mut x_lift = Vec::with_capacity(u_sh_p61.len());
    let mut z_l = Vec::with_capacity(u_sh_p61.len());
    let bias14 = if id == 0 { 1u64 << 14 } else { 0 };
    for (&u_p, lc) in u_sh_p61.iter().zip(lift_pads.as_chunks::<5>().0) {
        let yc = if id == 0 { add(u_p, BIAS51) } else { u_p };
        let xl = (516 * (yc >> 54) + bias14) & MASK43;
        let zl = (xl + lc[0]) & 0xffff;
        y_adj.push(yc);
        x_lift.push(xl);
        z_l.push(zl);
    }
    (y_adj, x_lift, z_l)
}

#[inline]
pub fn lift_round2_vec(id: usize, x_lift: &[u64], lift_pads: &[u64], z_l_open: &[u64]) -> Vec<u64> {
    let pub_f = u64::from(id == 0);
    x_lift
        .iter()
        .zip(lift_pads.as_chunks::<5>().0)
        .zip(z_l_open)
        .map(|((&xl, lc), &zl)| {
            let u_lo = zl & 0x7fff;
            let z_top = (zl >> 15) & 1;
            let c_sh = if z_top == 0 {
                lc[2]
            } else {
                pub_f.wrapping_sub(lc[2]) & MASK43
            };
            let e_sh = pub_f
                .wrapping_mul(u_lo)
                .wrapping_add(c_sh << 15)
                .wrapping_sub(lc[1])
                & MASK43;
            xl.wrapping_sub(e_sh).wrapping_add(lc[4]) & MASK43
        })
        .collect()
}

#[inline]
pub fn lift_finish_vec(id: usize, y_adj: &[u64], lift_pads: &[u64], k_plus_rk: &[u64]) -> Vec<Q> {
    y_adj
        .iter()
        .zip(lift_pads.as_chunks::<5>().0)
        .zip(k_plus_rk)
        .map(|((&yc, lc), &kpr)| {
            let base = if id == 0 { kpr } else { 0 };
            let k_sh_d = base.wrapping_sub(lc[3]) & LOW;
            let p_coord = if id == 0 { sub(yc, BIAS51) } else { yc };
            Q((yc & LOW).wrapping_sub(k_sh_d) & LOW, p_coord)
        })
        .collect()
}

pub const INIT: u64 = 1;
pub const BEGIN: u64 = 2;
pub const FINISH: u64 = 3;
pub const COMMIT: u64 = 4;
pub const STATUS: u64 = 5;
pub const STOP: u64 = 6;
pub const BIO: u64 = 7;
pub const POLY: u64 = 8;
pub const FOLD: u64 = 9;
pub const STALE: u64 = 10;
pub const NETWORK: u64 = 11;
pub const ADJOINT: u64 = 12;
pub const STEP_P: u64 = 13;
pub const STEP_L1: u64 = 14;
pub const STEP_L2: u64 = 15;
pub const STEP_UPD: u64 = 16;
pub const STEP_Y: u64 = 17;
pub const GDN_BENCH: u64 = 18;
pub const PCG_SETUP: u64 = 19;
pub const OK: u64 = 0;

fn local_threads() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get().min(8))
}

pub fn read_q(words: &[u64]) -> io::Result<Vec<Q>> {
    ensure(words.len().is_multiple_of(2), "partial CRT word")?;
    words
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| {
            ensure(p[0] < DELTA && p[1] < P, "invalid CRT residue")?;
            Ok(Q(p[0], p[1]))
        })
        .collect()
}

struct PendingStep {
    x_p: Vec<Q>,
    v_sh: Vec<u64>,
    k_pub: Vec<u64>,
    dk_open: Vec<Q>,
    sk_sh: Vec<Q>,
    y_adj: Vec<u64>,
    x_lift: Vec<u64>,
    u_sh_q: Vec<Q>,
}

struct ActiveEpoch {
    d: usize,
    ny: usize,
    nsec: usize,
    t: usize,
    mode: u64,
    step: usize,
    next: Vec<Q>,
    corr_p: Vec<u64>,
    corr_y: Vec<u64>,
    lift_corr: Vec<u64>,
    beaver: StepBeaver,
    poly_masks: Vec<[epoch::Ext; 3]>,
    all_openings: Vec<u64>,
    p_shares: Vec<u64>,
    u_shares_p61: Vec<u64>,
    keys_pub: Vec<u64>,
    y_raw_vals: Vec<Q>,
    y_pads: Vec<u64>,
    pending: Option<PendingStep>,
}

struct PreparedHalf {
    p_shares: Vec<u64>,
    y_raw_vals: Vec<Q>,
    y_pads: Vec<u64>,
    next: Vec<Q>,
    d: usize,
    t: usize,
    keys_pub: Vec<u64>,
    u_shares_p61: Vec<u64>,
    poly_masks: Vec<[epoch::Ext; 3]>,
}

struct AdjointProver {
    table: epoch::ProductSum,
    masks: Vec<[epoch::Ext; 3]>,
    round: usize,
}

struct RankInfo {
    d: usize,
    t: usize,
    keys_pub: Vec<u64>,
    u_sh_p61: Vec<u64>,
    poly_masks: Vec<[epoch::Ext; 3]>,
}

#[allow(clippy::too_many_arguments)]
fn apply_beaver_outer(
    id: usize,
    dst: &mut [Q],
    rows: usize,
    cols: usize,
    du: &[Q],
    db: &[Q],
    a_u: &[Q],
    b_vec: &[Q],
    c_mat: &[Q],
) {
    for i in 0..rows {
        let du_i = du[i];
        let au_i = a_u[i];
        let dst_row = &mut dst[i * cols..(i + 1) * cols];
        let c_row = &c_mat[i * cols..(i + 1) * cols];
        for j in 0..cols {
            let pub_term = if id == 0 { du_i.times(db[j]) } else { Q::default() };
            let delta = pub_term
                .plus(du_i.times(b_vec[j]))
                .plus(au_i.times(db[j]))
                .plus(c_row[j]);
            dst_row[j] = dst_row[j].plus(delta);
        }
    }
}

// The high-water mark is independent of the committed snapshot. A validated
// prepared snapshot survives a worker restart during the commit broadcast.
pub fn serve(id: usize, dir: &Path, mut ctrl: UnixStream, malicious_range: bool) -> io::Result<()> {
    let lock = File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("lock"))?;
    lock.try_lock().map_err(io::Error::other)?;
    let path = dir.join("checkpoint");
    let load = || -> io::Result<(u64, Vec<u64>, Vec<Q>)> {
        let v = decode(&fs::read(&path)?)?;
        ensure(
            v.len() >= 2 && v[1] <= v.len() as u64 - 2,
            "invalid checkpoint",
        )?;
        let cut = 2 + v[1] as usize;
        Ok((v[0], v[2..cut].to_vec(), read_q(&v[cut..])?))
    };
    let (mut base, mut previous, mut state) = if path.exists() {
        load()?
    } else {
        (0, vec![], vec![])
    };
    let mut high = if dir.join("spent").exists() {
        u64::from_le_bytes(
            fs::read(dir.join("spent"))?
                .try_into()
                .map_err(|_| invalid("torn latch"))?,
        )
    } else {
        0
    };
    ensure(high >= base, "lost epoch latch")?;

    let mut active: Option<ActiveEpoch> = None;
    let mut half: Option<PreparedHalf> = None;
    let mut range: Option<epoch::ProductSum> = None;
    let mut adj_prover: Option<AdjointProver> = None;
    let mut rank_info: Option<RankInfo> = None;
    let mut mesh: Option<Mesh> = None;

    loop {
        let req = recv(&mut ctrl)?;
        let (&op, p) = req
            .split_first()
            .ok_or_else(|| invalid("missing command"))?;
        let response = match op {
            INIT => {
                ensure(!path.exists() && high == 0, "existing enrollment")?;
                state = read_q(p)?;
                ensure(!state.is_empty(), "empty enrollment")?;
                let mut record = vec![0, 0];
                record.extend(p);
                durable(dir, "checkpoint", &encode(&record))?;
                vec![OK]
            }
            STATUS => {
                let mut v = vec![high, base];
                v.extend(&previous);
                v
            }
            PCG_SETUP => {
                drop(mesh.take());
                let m = Mesh::setup(id, dir, &mut ctrl, p)?;
                let bytes = m.silent.key_bytes() as u64;
                mesh = Some(m);
                vec![OK, bytes]
            }
            BEGIN => {
                ensure(p.len() == 5, "invalid begin")?;
                let (epoch, parent, d, t, mode) =
                    (p[0], p[1], p[2] as usize, p[3] as usize, p[4]);
                if epoch <= high || parent != base {
                    vec![STALE]
                } else {
                    let ny = ny_for(d);
                    let nsec = C127_DEG * ny;
                    ensure(
                        (1..=512).contains(&d)
                            && (1..=1024).contains(&t)
                            && (mode == 0 || mode == 1)
                            && state.len() == nsec + d * (d + nsec),
                        "invalid crossing shape",
                    )?;
                    let mesh = mesh.as_mut().ok_or_else(|| invalid("no PCG mesh"))?;
                    high = epoch;
                    durable(dir, "spent", &high.to_le_bytes())?;
                    let sent0 = mesh.sent;
                    let tic = std::time::Instant::now();
                    let corr = mesh.epoch(epoch, d, t, mode, local_threads())?;
                    let expand_ns = tic.elapsed().as_nanos() as u64;
                    active = Some(ActiveEpoch {
                        d,
                        ny,
                        nsec,
                        t,
                        mode,
                        step: 0,
                        next: state.clone(),
                        corr_p: corr.corr_p,
                        corr_y: corr.corr_y,
                        lift_corr: corr.lift,
                        beaver: corr.beaver,
                        poly_masks: corr.masks,
                        all_openings: Vec::with_capacity(2 * t * d),
                        p_shares: Vec::with_capacity(t * d),
                        u_shares_p61: Vec::with_capacity(t * d),
                        keys_pub: Vec::with_capacity(t * d),
                        y_raw_vals: Vec::with_capacity(t * d),
                        y_pads: Vec::with_capacity(3 * t * d),
                        pending: None,
                    });
                    half = None;
                    range = None;
                    adj_prover = None;
                    rank_info = None;
                    vec![OK, mesh.sent - sent0, expand_ns]
                }
            }
            STEP_P => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                ensure(ep.pending.is_none() && ep.step < ep.t, "step out of order")?;
                let (d, nsec) = (ep.d, ep.nsec);
                let ct_words = 2 * (d + nsec);
                let expected_len = ct_words + d + if ep.mode == 0 { d } else { 2 * d };
                ensure(p.len() == expected_len, "invalid STEP_P payload")?;

                let ct_k = read_q(&p[..ct_words])?;
                let v_sh = p[ct_words..ct_words + d].to_vec();
                ensure(v_sh.iter().all(|&x| x < P), "invalid v_sh residue")?;

                let (k_pub, k_sh) = if ep.mode == 0 {
                    let kp = p[ct_words + d..].to_vec();
                    ensure(kp.iter().all(|&x| x < P), "invalid public k")?;
                    ep.keys_pub.extend_from_slice(&kp);
                    (kp, vec![])
                } else {
                    (vec![], read_q(&p[ct_words + d..])?)
                };

                let mut x_p = contract(&ep.next[nsec..], d, nsec, &ct_k[..d], &ct_k[d..]);
                if id == 0 {
                    for v in &mut x_p {
                        *v = v.plus(Q::small(QUARTER as i64));
                    }
                }
                let cp_slice = &ep.corr_p[ep.step * 3 * d..(ep.step + 1) * 3 * d];
                let mut open_p = masked(&x_p, cp_slice);
                if malicious_range && ep.step == 0 {
                    open_p[0] = DELTA;
                }
                ep.all_openings.extend_from_slice(&open_p);

                let mut resp = open_p;
                if let StepBeaver::ShK(ref bvs) = ep.beaver {
                    let bv = &bvs[ep.step];
                    for (&s_i, &as_i) in ep.next[..nsec].iter().zip(&bv.a_s) {
                        resp.extend(s_i.minus(as_i).words());
                    }
                    for (&k_i, &bk_i) in k_sh.iter().zip(&bv.b_k) {
                        resp.extend(k_i.minus(bk_i).words());
                    }
                }

                ep.pending = Some(PendingStep {
                    x_p,
                    v_sh,
                    k_pub,
                    dk_open: vec![],
                    sk_sh: vec![],
                    y_adj: vec![],
                    x_lift: vec![],
                    u_sh_q: vec![],
                });
                resp
            }
            STEP_L1 => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.as_mut().ok_or_else(|| invalid("missing STEP_P"))?;
                let (d, ny, nsec) = (ep.d, ep.ny, ep.nsec);
                let expected = if ep.mode == 0 {
                    d
                } else {
                    d + 2 * (nsec + d)
                };
                ensure(p.len() == expected, "invalid STEP_L1 payload")?;
                let z_p = &p[..d];
                ensure(z_p.iter().all(|&x| x < DELTA), "noncanonical z_p")?;

                let cp_slice = &ep.corr_p[ep.step * 3 * d..(ep.step + 1) * 3 * d];
                let p_sh = extract(id, &st.x_p, cp_slice, z_p, INV_DELTA);
                let u_sh_p61: Vec<u64> = st
                    .v_sh
                    .iter()
                    .zip(&p_sh)
                    .map(|(&vi, &pi)| sub(vi, pi))
                    .collect();
                ep.p_shares.extend_from_slice(&p_sh);
                ep.u_shares_p61.extend_from_slice(&u_sh_p61);

                // Compute [sk_t]_{q, id} = [s(Y, eta) * k_t]_{q, id}
                let mut sk_sh = Vec::with_capacity(nsec);
                if ep.mode == 0 {
                    let k_q: Vec<Q> = st
                        .k_pub
                        .iter()
                        .map(|&kv| {
                            let signed = if kv > P / 2 {
                                -((P - kv) as i64)
                            } else {
                                kv as i64
                            };
                            Q::small(signed)
                        })
                        .collect();
                    for l in 0..C127_DEG {
                        let prod = negacyclic_sparse(&ep.next[l * ny..(l + 1) * ny], &k_q);
                        sk_sh.extend_from_slice(&prod);
                    }
                } else {
                    let ds_dk = read_q(&p[d..])?;
                    let (ds, dk) = ds_dk.split_at(nsec);
                    st.dk_open = dk.to_vec();
                    let StepBeaver::ShK(ref bvs) = ep.beaver else {
                        unreachable!()
                    };
                    let bv = &bvs[ep.step];
                    for l in 0..C127_DEG {
                        let r_ny = l * ny..(l + 1) * ny;
                        let t1 = negacyclic_sparse(&ds[r_ny.clone()], &bv.b_k);
                        let t2 = negacyclic_sparse(&bv.a_s[r_ny.clone()], dk);
                        let t_pub = if id == 0 {
                            negacyclic_sparse(&ds[r_ny.clone()], dk)
                        } else {
                            vec![Q::default(); ny]
                        };
                        for y in 0..ny {
                            sk_sh.push(
                                t_pub[y]
                                    .plus(t1[y])
                                    .plus(t2[y])
                                    .plus(bv.c_sk[l * ny + y]),
                            );
                        }
                    }
                }
                st.sk_sh = sk_sh;

                let lc_slice = &ep.lift_corr[ep.step * 5 * d..(ep.step + 1) * 5 * d];
                let (y_adj, x_lift, z_l) = lift_round1_vec(id, &u_sh_p61, lc_slice);
                st.y_adj = y_adj;
                st.x_lift = x_lift;
                z_l
            }
            STEP_L2 => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.as_ref().ok_or_else(|| invalid("missing STEP_L1"))?;
                let d = ep.d;
                ensure(p.len() == d && p.iter().all(|&x| x < 0x10000), "invalid z_l")?;
                let lc_slice = &ep.lift_corr[ep.step * 5 * d..(ep.step + 1) * 5 * d];
                lift_round2_vec(id, &st.x_lift, lc_slice, p)
            }
            STEP_UPD => {
                let ep = active.as_mut().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.as_mut().ok_or_else(|| invalid("missing STEP_L2"))?;
                let (d, nsec) = (ep.d, ep.nsec);
                ensure(p.len() == d && p.iter().all(|&x| x < DELTA), "invalid k_plus_rk")?;
                let lc_slice = &ep.lift_corr[ep.step * 5 * d..(ep.step + 1) * 5 * d];
                let u_sh_q = lift_finish_vec(id, &st.y_adj, lc_slice, p);

                let (a_u, b_sk) = match ep.beaver {
                    StepBeaver::PubK(ref bvs) => (&bvs[ep.step].a_u, &bvs[ep.step].b_sk),
                    StepBeaver::ShK(ref bvs) => (&bvs[ep.step].a_u, &bvs[ep.step].b_sk),
                };
                let mut resp = Vec::with_capacity(2 * (d + nsec));
                for (&u_i, &au_i) in u_sh_q.iter().zip(a_u) {
                    resp.extend(u_i.minus(au_i).words());
                }
                for (&sk_i, &bsk_i) in st.sk_sh.iter().zip(b_sk) {
                    resp.extend(sk_i.minus(bsk_i).words());
                }
                st.u_sh_q = u_sh_q;
                resp
            }
            STEP_Y => {
                let mut ep = active.take().ok_or_else(|| invalid("no active epoch"))?;
                let st = ep.pending.take().ok_or_else(|| invalid("missing STEP_UPD"))?;
                let (d, nsec) = (ep.d, ep.nsec);
                let du_dsk_words = 2 * (d + nsec);
                let ct_words = 2 * (d + nsec);
                ensure(p.len() == du_dsk_words + ct_words, "invalid STEP_Y payload")?;

                let du_dsk = read_q(&p[..du_dsk_words])?;
                let (du, dsk) = du_dsk.split_at(d);
                let ct_q = read_q(&p[du_dsk_words..])?;

                let stride = d + nsec;
                match ep.beaver {
                    StepBeaver::PubK(ref bvs) => {
                        let bv = &bvs[ep.step];
                        let k_q: Vec<Q> = st
                            .k_pub
                            .iter()
                            .map(|&kv| {
                                let signed = if kv > P / 2 {
                                    -((P - kv) as i64)
                                } else {
                                    kv as i64
                                };
                                Q::small(signed)
                            })
                            .collect();
                        for (i, row) in ep.next[nsec..].chunks_exact_mut(stride).enumerate() {
                            let ui = st.u_sh_q[i];
                            for (rj, &kj) in row[..d].iter_mut().zip(&k_q) {
                                *rj = rj.plus(ui.times(kj));
                            }
                            let c_row = &bv.c_usk[i * nsec..(i + 1) * nsec];
                            let du_i = du[i];
                            let au_i = bv.a_u[i];
                            for m in 0..nsec {
                                let pub_t = if id == 0 {
                                    du_i.times(dsk[m])
                                } else {
                                    Q::default()
                                };
                                let delta = pub_t
                                    .plus(du_i.times(bv.b_sk[m]))
                                    .plus(au_i.times(dsk[m]))
                                    .plus(c_row[m]);
                                row[d + m] = row[d + m].plus(delta);
                            }
                        }
                    }
                    StepBeaver::ShK(ref bvs) => {
                        let bv = &bvs[ep.step];
                        let dk = &st.dk_open;
                        for (i, row) in ep.next[nsec..].chunks_exact_mut(stride).enumerate() {
                            let du_i = du[i];
                            let au_i = bv.a_u[i];
                            let cuk_row = &bv.c_uk[i * d..(i + 1) * d];
                            for j in 0..d {
                                let pub_t = if id == 0 {
                                    du_i.times(dk[j])
                                } else {
                                    Q::default()
                                };
                                let delta = pub_t
                                    .plus(du_i.times(bv.b_k[j]))
                                    .plus(au_i.times(dk[j]))
                                    .plus(cuk_row[j]);
                                row[j] = row[j].plus(delta);
                            }
                            let cusk_row = &bv.c_usk[i * nsec..(i + 1) * nsec];
                            for m in 0..nsec {
                                let pub_t = if id == 0 {
                                    du_i.times(dsk[m])
                                } else {
                                    Q::default()
                                };
                                let delta = pub_t
                                    .plus(du_i.times(bv.b_sk[m]))
                                    .plus(au_i.times(dsk[m]))
                                    .plus(cusk_row[m]);
                                row[d + m] = row[d + m].plus(delta);
                            }
                        }
                    }
                }

                let mut x_y = contract(&ep.next[nsec..], d, nsec, &ct_q[..d], &ct_q[d..]);
                if id == 0 {
                    for v in &mut x_y {
                        *v = v.plus(Q::small(QUARTER as i64));
                    }
                }
                let cy_slice = &ep.corr_y[ep.step * 3 * d..(ep.step + 1) * 3 * d];
                let open_y = masked(&x_y, cy_slice);
                ep.all_openings.extend_from_slice(&open_y);
                ep.y_raw_vals.extend(x_y);
                ep.y_pads.extend_from_slice(cy_slice);
                ep.step += 1;

                if ep.step == ep.t {
                    range = Some(epoch::ProductSum::range(&ep.all_openings));
                    half = Some(PreparedHalf {
                        p_shares: ep.p_shares,
                        y_raw_vals: ep.y_raw_vals,
                        y_pads: ep.y_pads,
                        next: ep.next,
                        d: ep.d,
                        t: ep.t,
                        keys_pub: ep.keys_pub,
                        u_shares_p61: ep.u_shares_p61,
                        poly_masks: ep.poly_masks,
                    });
                } else {
                    active = Some(ep);
                }
                open_y
            }
            POLY => {
                if let Some(table) = range.as_ref() {
                    ensure(table.remaining() > 1, "spent polynomial")?;
                    table.polynomial().into_iter().flat_map(|e| e.0).collect()
                } else if let Some(ap) = adj_prover.as_ref() {
                    ensure(ap.table.remaining() > 1, "spent adjoint polynomial")?;
                    let poly = ap.table.polynomial();
                    let m = ap.masks[ap.round];
                    [
                        poly[0].plus(m[0]),
                        poly[1].plus(m[1]),
                        poly[2].plus(m[2]),
                    ]
                    .into_iter()
                    .flat_map(|e| e.0)
                    .collect()
                } else {
                    return Err(invalid("no sumcheck instance"));
                }
            }
            FOLD => {
                ensure(p.len() == 5 && p.iter().all(|&x| x < P), "invalid challenge")?;
                let chal = epoch::Ext(p.try_into().unwrap());
                if let Some(table) = range.as_mut() {
                    ensure(table.remaining() > 1, "spent range fold")?;
                    table.fold(chal);
                    vec![OK]
                } else if let Some(ap) = adj_prover.as_mut() {
                    ensure(ap.table.remaining() > 1, "spent adjoint fold")?;
                    ap.table.fold(chal);
                    ap.round += 1;
                    if ap.table.remaining() == 1 {
                        // Return terminal (f[0], g_id[0]) so verifier checks f[0] * sum_id g_id[0] == claim!
                        let mut out = vec![OK];
                        out.extend(ap.table.f[0].0);
                        out.extend(ap.table.g[0].0);
                        out
                    } else {
                        vec![OK]
                    }
                } else {
                    return Err(invalid("no sumcheck instance"));
                }
            }
            FINISH => {
                ensure(
                    p.first() == Some(&high)
                        && range.as_ref().is_some_and(|t| t.remaining() == 1),
                    "incomplete opening",
                )?;
                let prep = half.take().ok_or_else(|| invalid("spent opening"))?;
                ensure(
                    p.len() == prep.y_raw_vals.len() + 1 && p[1..].iter().all(|&v| v < DELTA),
                    "noncanonical opening",
                )?;
                let y = extract(id, &prep.y_raw_vals, &prep.y_pads, &p[1..], INV_DELTA);
                let mut py = Vec::with_capacity(prep.p_shares.len() + y.len());
                py.extend_from_slice(&prep.p_shares);
                py.extend_from_slice(&y);

                let mut record = vec![high, py.len() as u64];
                record.extend(&py);
                record.extend(prep.next.into_iter().flat_map(Q::words));
                durable(dir, "prepared", &encode(&record))?;
                range = None;
                rank_info = Some(RankInfo {
                    d: prep.d,
                    t: prep.t,
                    keys_pub: prep.keys_pub,
                    u_sh_p61: prep.u_shares_p61,
                    poly_masks: prep.poly_masks,
                });
                py
            }
            ADJOINT => {
                let RankInfo {
                    d,
                    t,
                    keys_pub,
                    u_sh_p61,
                    poly_masks,
                } = rank_info
                    .take()
                    .ok_or_else(|| invalid("missing rank updates"))?;
                ensure(
                    half.is_none()
                        && keys_pub.len() == d * t
                        && p.len() == d * t + 5 * (2 * d + 2 * t)
                        && p.iter().all(|&v| v < P),
                    "invalid adjoint challenge",
                )?;
                let (q, words) = p.split_at(d * t);
                let exts: Vec<epoch::Ext> = words
                    .as_chunks::<5>()
                    .0
                    .iter()
                    .map(|&v| epoch::Ext(v))
                    .collect();
                let table = epoch::adjoint_factors(
                    &keys_pub,
                    &u_sh_p61,
                    q,
                    &exts[..d],
                    &exts[d..2 * d],
                    &exts[2 * d..2 * d + t],
                    &exts[2 * d + t..],
                )
                .0;
                if table.remaining() == 1 {
                    let mut out = vec![OK];
                    out.extend(table.f[0].0);
                    out.extend(table.g[0].0);
                    out
                } else {
                    adj_prover = Some(AdjointProver {
                        table,
                        masks: poly_masks,
                        round: 0,
                    });
                    vec![OK]
                }
            }
            COMMIT => {
                ensure(p == [high] && high != 0, "wrong commit epoch")?;
                adj_prover = None;
                if base != high {
                    let prepared = dir.join("prepared");
                    let mut f = File::open(&prepared)?;
                    let mut tag = [0; 8];
                    f.read_exact(&mut tag)?;
                    ensure(tag == high.to_le_bytes(), "wrong prepared epoch")?;
                    fs::rename(prepared, &path)?;
                    File::open(dir)?.sync_all()?;
                    (base, previous, state) = load()?;
                }
                vec![OK]
            }
            NETWORK => {
                let m = mesh.as_mut().ok_or_else(|| invalid("no PCG mesh"))?;
                network(id, dir, &mut ctrl, p, m)?;
                vec![OK]
            }
            GDN_BENCH => {
                let m = mesh.as_mut().ok_or_else(|| invalid("no PCG mesh"))?;
                gdn_bench_worker(id, &mut ctrl, p, m)?;
                vec![OK]
            }
            BIO => {
                crate::biometric::worker(id, dir, &mut ctrl, p)?;
                vec![OK]
            }
            STOP => {
                send(&mut ctrl, &[OK])?;
                return Ok(());
            }
            _ => return Err(invalid("unknown command")),
        };
        send(&mut ctrl, &response)?;
    }
}

// Independent socket sessions share a bounded head-computation pool inside
// this worker over odd-conductor C_{127}^{(7)} (N_sec = 18 * ny >= 4,608).
fn network(id: usize, dir: &Path, c: &mut UnixStream, p: &[u64], mesh: &mut Mesh) -> io::Result<()> {
    use std::os::unix::net::UnixListener;
    use std::sync::{mpsc, Arc, Mutex};
    ensure(p.len() >= 5, "network setup")?;
    let (d, h, threads, b, rounds) = (p[0] as usize, p[1] as usize, p[2] as usize, p[3] as usize, p[4] as usize);
    let nsec = nsec_for(d);
    let head_q = d * (d + nsec);
    let ct_q_head = d + nsec;
    ensure(
        (1..=512).contains(&d)
            && (1..=64).contains(&h)
            && (1..=22).contains(&threads)
            && (1..=32).contains(&b)
            && (1..=1024).contains(&rounds)
            && p.len() == 5 + 2 * h * head_q,
        "network geometry",
    )?;
    let state = read_q(&p[5..])?;
    // every (session, round) opening gets its own pads, expanded from the pair seeds
    let spec = crate::silent::Spec { pads: b * rounds * h * d, lifts: 0, rounds: 0, beaver: None };
    let pads_all = mesh.expand(1, &spec, threads)?.pads;
    let controller = isolation::peer(c)?;
    let addr = dir.join("network");
    let listen = UnixListener::bind(&addr)?;
    send(c, &[OK])?;
    type Job = (usize, Arc<Vec<Q>>, mpsc::Sender<(usize, Vec<Q>)>);
    let (queue, jobs) = mpsc::channel::<Job>();
    let jobs = Mutex::new(jobs);
    std::thread::scope(|scope| -> io::Result<()> {
        for _ in 0..threads {
            let state_ref = &state;
            let jobs_ref = &jobs;
            scope.spawn(move || loop {
                let task = jobs_ref.lock().unwrap().recv();
                let Ok((head, ct, reply)) = task else { break };
                let row = &state_ref[head * head_q..(head + 1) * head_q];
                let start = head * ct_q_head;
                let out = contract(
                    row,
                    d,
                    nsec,
                    &ct[start..start + d],
                    &ct[start + d..start + ct_q_head],
                );
                let _ = reply.send((head, out));
            });
        }
        let mut clients = Vec::with_capacity(b);
        for slot in 0..b {
            let (mut sock, _) = listen.accept()?;
            ensure(
                isolation::peer(&sock)? == controller,
                "network peer identity",
            )?;
            let q = queue.clone();
            let pads_all = &pads_all;
            clients.push(scope.spawn(move || -> io::Result<()> {
                ensure(recv(&mut sock)? == [rounds as u64], "network session rounds")?;
                let stride = 3 * h * d;
                let prep = &pads_all[slot * rounds * stride..(slot + 1) * rounds * stride];
                let latch = format!("network-{slot}");
                let base = if dir.join(&latch).exists() {
                    u64::from_le_bytes(
                        fs::read(dir.join(&latch))?
                            .try_into()
                            .map_err(|_| invalid("torn network latch"))?,
                    )
                } else {
                    0
                };
                send(&mut sock, &[base])?;
                for (round, pads) in prep.chunks_exact(stride).enumerate() {
                    let request = recv(&mut sock)?;
                    let epoch = base
                        .checked_add(1 + round as u64)
                        .ok_or_else(|| invalid("spent epoch space"))?;
                    ensure(
                        request.len() == 1 + 2 * h * ct_q_head && request[0] == epoch,
                        "unexpected network request",
                    )?;
                    let ct = Arc::new(read_q(&request[1..])?);
                    let (tx, rx) = mpsc::channel();
                    for j in 0..h {
                        q.send((j, ct.clone(), tx.clone()))
                            .map_err(io::Error::other)?;
                    }
                    drop(tx);
                    let mut x = vec![Q::default(); h * d];
                    for (j, head) in rx {
                        x[j * d..(j + 1) * d].copy_from_slice(&head);
                    }
                    if id == 0 {
                        for v in &mut x {
                            *v = v.plus(Q::small(QUARTER as i64));
                        }
                    }
                    durable(dir, &latch, &epoch.to_le_bytes())?;
                    send(&mut sock, &masked(&x, pads))?;
                    let opened = recv(&mut sock)?;
                    ensure(
                        opened.len() == h * d && opened.iter().all(|&v| v < DELTA),
                        "invalid batch opening",
                    )?;
                    send(&mut sock, &extract(id, &x, pads, &opened, INV_DELTA))?;
                }
                Ok(())
            }));
        }
        drop(queue);
        for task in clients {
            task.join().unwrap()?;
        }
        Ok(())
    })?;
    fs::remove_file(addr)
}

/// Multi-head 3-OS-process `Dark-GDN` continual step worker (`C_{127}^{(7)}`, `N_sec = 4,608`)
/// executing real multi-round socket crossings (`ct_k -> p_t -> u_sh -> Riesel lift -> Beaver update -> ct_q -> y_t`)
/// in BOTH `pubk` (`mode = 0`) and `shk` (`mode = 1`, dual-shared `(k_sh, u_sh)`) modes!
fn gdn_bench_worker(id: usize, ctrl: &mut UnixStream, p: &[u64], mesh: &mut Mesh) -> io::Result<()> {
    ensure(p.len() >= 5, "short GDN_BENCH setup")?;
    let (d, h, threads, mode, total_steps) = (
        p[0] as usize,
        p[1] as usize,
        p[2] as usize,
        p[3],
        p[4] as usize,
    );
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    let head_state_q = nsec + d * (d + nsec);
    let state_words = 2 * h * head_state_q;
    let off0 = 5 + state_words;
    ensure(
        (1..=256).contains(&d)
            && (1..=32).contains(&h)
            && (1..=22).contains(&threads)
            && (mode == 0 || mode == 1)
            && total_steps < (1 << 20) - 1
            && p.len() == off0,
        "invalid GDN_BENCH geometry",
    )?;

    let mut heads_state: Vec<Vec<Q>> = p[5..off0]
        .chunks_exact(2 * head_state_q)
        .map(read_q)
        .collect::<io::Result<_>>()?;
    let spec = crate::silent::Spec { pads: 2 * h * d, lifts: h * d, rounds: 0, beaver: Some((d, h, mode)) };
    // Offline phase of one step: expand batch `b` (`[b]` from the controller). A batch that was
    // already expanded is punctured, so it is refused on every worker.
    let prep = |ctrl: &mut UnixStream, mesh: &mut Mesh| -> io::Result<Option<crate::silent::Material>> {
        let req = recv(ctrl)?;
        ensure(req.len() == 1, "GDN prep request")?;
        let sent0 = mesh.sent;
        let tic = std::time::Instant::now();
        match mesh.expand(req[0], &spec, threads) {
            Ok(m) => {
                send(ctrl, &[OK, mesh.sent - sent0, tic.elapsed().as_nanos() as u64])?;
                Ok(Some(m))
            }
            Err(_) => {
                send(ctrl, &[STALE])?;
                Ok(None)
            }
        }
    };

    send(ctrl, &[OK])?;

    let chunk_h = h.div_ceil(threads);
    let ct_h_q = d + nsec;

    for _step in 0..total_steps {
        let Some(mat) = prep(ctrl, mesh)? else {
            return Err(invalid("GDN step correlations refused"));
        };
        let (cp_step, cy_step) = mat.pads.split_at(3 * h * d);
        let lc_step = &mat.lift[..];
        let beaver = mat.beaver.expect("step Beaver sets");
        // Round 1: recv [ct_k (h * ct_h_q Qs), v_sh (h * d u64s), k_pub (h*d) OR k_sh (h*d Qs)]
        let r1 = recv(ctrl)?;
        let ct_words = 2 * h * ct_h_q;
        let exp_r1 = ct_words + h * d + if mode == 0 { h * d } else { 2 * h * d };
        ensure(r1.len() == exp_r1, "GDN R1 shape")?;
        let ct_k = read_q(&r1[..ct_words])?;
        let v_sh = &r1[ct_words..ct_words + h * d];
        let (k_pub, k_sh) = if mode == 0 {
            (&r1[ct_words + h * d..], Vec::new())
        } else {
            (&[][..], read_q(&r1[ct_words + h * d..])?)
        };

        let mut x_p = vec![Q::default(); h * d];
        std::thread::scope(|s| {
            for (cid, (st_ch, xp_ch)) in heads_state
                .chunks(chunk_h)
                .zip(x_p.chunks_mut(chunk_h * d))
                .enumerate()
            {
                let h0 = cid * chunk_h;
                let ctk_ref = &ct_k;
                s.spawn(move || {
                    for ( idx, st_h) in st_ch.iter().enumerate() {
                        let hh = h0 + idx;
                        let cs = hh * ct_h_q;
                        let out = contract(
                            &st_h[nsec..],
                            d,
                            nsec,
                            &ctk_ref[cs..cs + d],
                            &ctk_ref[cs + d..cs + ct_h_q],
                        );
                        xp_ch[idx * d..(idx + 1) * d].copy_from_slice(&out);
                    }
                });
            }
        });
        if id == 0 {
            for v in &mut x_p {
                *v = v.plus(Q::small(QUARTER as i64));
            }
        }
        let mut msg1 = masked(&x_p, cp_step);
        if let StepBeaver::ShK(ref bvs) = beaver {
            for hh in 0..h {
                for (&s_i, &as_i) in heads_state[hh][..nsec].iter().zip(&bvs[hh].a_s) {
                    msg1.extend(s_i.minus(as_i).words());
                }
                for (&k_i, &bk_i) in k_sh[hh * d..(hh + 1) * d].iter().zip(&bvs[hh].b_k) {
                    msg1.extend(k_i.minus(bk_i).words());
                }
            }
        }
        send(ctrl, &msg1)?;

        // Round 2: recv z_p (+ ds, dk in shk) -> extract p_sh, u_sh = v_sh - p_sh, compute sk_sh, send z_l
        let r2 = recv(ctrl)?;
        let z_p = &r2[..h * d];
        let p_sh = extract(id, &x_p, cp_step, z_p, INV_DELTA);
        let u_sh_p61: Vec<u64> = v_sh.iter().zip(&p_sh).map(|(&vi, &pi)| sub(vi, pi)).collect();

        let (ds_all, dk_all) = if mode == 1 {
            let qs = read_q(&r2[h * d..])?;
            let mut ds_v = Vec::with_capacity(h * nsec);
            let mut dk_v = Vec::with_capacity(h * d);
            for ch in qs.chunks_exact(nsec + d) {
                ds_v.extend_from_slice(&ch[..nsec]);
                dk_v.extend_from_slice(&ch[nsec..]);
            }
            (ds_v, dk_v)
        } else {
            (Vec::new(), Vec::new())
        };

        let mut sk_sh = vec![Q::default(); h * nsec];
        std::thread::scope(|s| {
            for (cid, (st_ch, sk_ch)) in heads_state
                .chunks(chunk_h)
                .zip(sk_sh.chunks_mut(chunk_h * nsec))
                .enumerate()
            {
                let h0 = cid * chunk_h;
                let bv_ref = &beaver;
                let ds_ref = &ds_all;
                let dk_ref = &dk_all;
                s.spawn(move || {
                    for (idx, st_h) in st_ch.iter().enumerate() {
                        let hh = h0 + idx;
                        let dst_sk = &mut sk_ch[idx * nsec..(idx + 1) * nsec];
                        match bv_ref {
                            StepBeaver::PubK(_) => {
                                let k_q: Vec<Q> = k_pub[hh * d..(hh + 1) * d]
                                    .iter()
                                    .map(|&kv| {
                                        let sg = if kv > P / 2 { -((P - kv) as i64) } else { kv as i64 };
                                        Q::small(sg)
                                    })
                                    .collect();
                                for l in 0..C127_DEG {
                                    let prod = negacyclic_sparse(&st_h[l * ny..(l + 1) * ny], &k_q);
                                    dst_sk[l * ny..(l + 1) * ny].copy_from_slice(&prod);
                                }
                            }
                            StepBeaver::ShK(bvs) => {
                                let bv = &bvs[hh];
                                let ds_h = &ds_ref[hh * nsec..(hh + 1) * nsec];
                                let dk_h = &dk_ref[hh * d..(hh + 1) * d];
                                for l in 0..C127_DEG {
                                    let r_ny = l * ny..(l + 1) * ny;
                                    let t1 = negacyclic_sparse(&ds_h[r_ny.clone()], &bv.b_k);
                                    let t2 = negacyclic_sparse(&bv.a_s[r_ny.clone()], dk_h);
                                    let t_pub = if id == 0 {
                                        negacyclic_sparse(&ds_h[r_ny.clone()], dk_h)
                                    } else {
                                        vec![Q::default(); ny]
                                    };
                                    for y in 0..ny {
                                        dst_sk[l * ny + y] = t_pub[y]
                                            .plus(t1[y])
                                            .plus(t2[y])
                                            .plus(bv.c_sk[l * ny + y]);
                                    }
                                }
                            }
                        }
                    }
                });
            }
        });

        let (y_adj, x_lift, z_l) = lift_round1_vec(id, &u_sh_p61, lc_step);
        send(ctrl, &z_l)?;

        // Round 3: recv z_l_open -> send dm
        let z_l_open = recv(ctrl)?;
        let dm = lift_round2_vec(id, &x_lift, lc_step, &z_l_open);
        send(ctrl, &dm)?;

        // Round 4: recv k_plus_rk -> finish lift u_sh_q, send Beaver masked deltas (du, dsk)
        let k_plus_rk = recv(ctrl)?;
        let u_sh_q = lift_finish_vec(id, &y_adj, lc_step, &k_plus_rk);
        let mut msg4 = Vec::with_capacity(2 * h * (d + nsec));
        for hh in 0..h {
            let (au_h, bsk_h) = match beaver {
                StepBeaver::PubK(ref bvs) => (&bvs[hh].a_u, &bvs[hh].b_sk),
                StepBeaver::ShK(ref bvs) => (&bvs[hh].a_u, &bvs[hh].b_sk),
            };
            for (&u_i, &au_i) in u_sh_q[hh * d..(hh + 1) * d].iter().zip(au_h) {
                msg4.extend(u_i.minus(au_i).words());
            }
            for (&sk_i, &bsk_i) in sk_sh[hh * nsec..(hh + 1) * nsec].iter().zip(bsk_h) {
                msg4.extend(sk_i.minus(bsk_i).words());
            }
        }
        send(ctrl, &msg4)?;

        // Round 5: recv [du_dsk, ct_q] -> apply rank-1 dual-share update + contract ct_q -> send open_y
        let r5 = recv(ctrl)?;
        let du_dsk_words = 2 * h * (d + nsec);
        let du_dsk_qs = read_q(&r5[..du_dsk_words])?;
        let ct_q = read_q(&r5[du_dsk_words..])?;

        let mut x_y = vec![Q::default(); h * d];
        std::thread::scope(|s| {
            for (cid, (st_ch, xy_ch)) in heads_state
                .chunks_mut(chunk_h)
                .zip(x_y.chunks_mut(chunk_h * d))
                .enumerate()
            {
                let h0 = cid * chunk_h;
                let bv_ref = &beaver;
                let dudsk_ref = &du_dsk_qs;
                let uq_ref = &u_sh_q;
                let dk_ref = &dk_all;
                let ctq_ref = &ct_q;
                s.spawn(move || {
                    let stride = d + nsec;
                    for (idx, st_h) in st_ch.iter_mut().enumerate() {
                        let hh = h0 + idx;
                        let dd_h = &dudsk_ref[hh * (d + nsec)..(hh + 1) * (d + nsec)];
                        let (du_h, dsk_h) = dd_h.split_at(d);
                        let u_h = &uq_ref[hh * d..(hh + 1) * d];

                        match bv_ref {
                            StepBeaver::PubK(bvs) => {
                                let bv = &bvs[hh];
                                let k_q: Vec<Q> = k_pub[hh * d..(hh + 1) * d]
                                    .iter()
                                    .map(|&kv| {
                                        let sg = if kv > P / 2 { -((P - kv) as i64) } else { kv as i64 };
                                        Q::small(sg)
                                    })
                                    .collect();
                                for (i, row) in st_h[nsec..].chunks_exact_mut(stride).enumerate() {
                                    let ui = u_h[i];
                                    for (rj, &kj) in row[..d].iter_mut().zip(&k_q) {
                                        *rj = rj.plus(ui.times(kj));
                                    }
                                    apply_beaver_outer(
                                        id,
                                        &mut row[d..],
                                        1,
                                        nsec,
                                        &du_h[i..i + 1],
                                        dsk_h,
                                        &bv.a_u[i..i + 1],
                                        &bv.b_sk,
                                        &bv.c_usk[i * nsec..(i + 1) * nsec],
                                    );
                                }
                            }
                            StepBeaver::ShK(bvs) => {
                                let bv = &bvs[hh];
                                let dk_h = &dk_ref[hh * d..(hh + 1) * d];
                                for (i, row) in st_h[nsec..].chunks_exact_mut(stride).enumerate() {
                                    apply_beaver_outer(
                                        id,
                                        &mut row[..d],
                                        1,
                                        d,
                                        &du_h[i..i + 1],
                                        dk_h,
                                        &bv.a_u[i..i + 1],
                                        &bv.b_k,
                                        &bv.c_uk[i * d..(i + 1) * d],
                                    );
                                    apply_beaver_outer(
                                        id,
                                        &mut row[d..],
                                        1,
                                        nsec,
                                        &du_h[i..i + 1],
                                        dsk_h,
                                        &bv.a_u[i..i + 1],
                                        &bv.b_sk,
                                        &bv.c_usk[i * nsec..(i + 1) * nsec],
                                    );
                                }
                            }
                        }

                        let cs = hh * ct_h_q;
                        let out = contract(
                            &st_h[nsec..],
                            d,
                            nsec,
                            &ctq_ref[cs..cs + d],
                            &ctq_ref[cs + d..cs + ct_h_q],
                        );
                        xy_ch[idx * d..(idx + 1) * d].copy_from_slice(&out);
                    }
                });
            }
        });
        if id == 0 {
            for v in &mut x_y {
                *v = v.plus(Q::small(QUARTER as i64));
            }
        }
        send(ctrl, &masked(&x_y, cy_step))?;

        // Round 6: recv z_y -> return [p_sh || y_sh]
        let z_y = recv(ctrl)?;
        let y_sh = extract(id, &x_y, cy_step, &z_y, INV_DELTA);
        let mut out_py = Vec::with_capacity(2 * h * d);
        out_py.extend_from_slice(&p_sh);
        out_py.extend_from_slice(&y_sh);
        send(ctrl, &out_py)?;
    }
    // replay probe: re-expanding any consumed step must be refused
    ensure(prep(ctrl, mesh)?.is_none(), "consumed GDN batch expanded twice")?;

    Ok(())
}

/// Readout noise budget of one state row (`ValidationLiftAndRounding.readout_exact`): the readout noise
/// is `Σ_j S_ij ε_j` with `ε_j ∈ {-1, 0, 1}`, and the rounding is exact for noise in `[-Δ/4, Δ/4)`, so the
/// row's `ℓ1` norm must stay below `Δ/4 = 2^25`.
pub fn readout_budget_ok(row: &[i64]) -> bool {
    row.iter().map(|x| x.unsigned_abs() as u128).sum::<u128>() < QUARTER as u128
}

/// Lift window (`ValidationLiftAndRounding.lift_exact`): every share split and every pad lifts `u`
/// exactly when `-29 * 2^54 - 3 <= u + 2^51 <= 32 * 2^54 - 3`.
pub const LIFT_W_MIN: i128 = -(29i128 << 54) - 3;
pub const LIFT_W_MAX: i128 = (32i128 << 54) - 3;

#[cfg(test)]
mod gate_tests {
    use super::*;

    fn centred(x: u64) -> i128 {
        if x > P / 2 { x as i128 - P as i128 } else { x as i128 }
    }

    fn log2_binom(n: u64, k: u64) -> f64 {
        (0..k).map(|i| ((n - i) as f64).log2() - ((i + 1) as f64).log2()).sum()
    }

    /// Control: one call below the cap is served and charged; the next is refused and charges nothing. An
    /// uncapped connector (the construction before the cap) serves both.
    #[test]
    fn connector_refuses_the_call_that_crosses_the_row_cap() {
        let mut rng = Entropy::open().unwrap();
        let d = 256;
        let (_, secret) = sample_subring_secret(d, &mut rng);
        let q = vec![1i64; d];
        let (b, a) = secret.connector(&q, &mut rng).unwrap();
        assert_eq!((b.len(), a.len(), secret.rows_used()), (d, nsec_for(d), d as u64));
        secret.ledger.charge(TM_SECRET_ROW_CAP - 2 * d as u64, TM_SECRET_ROW_CAP).unwrap();
        assert!(secret.connector(&q, &mut rng).is_ok());
        assert_eq!(secret.rows_used(), TM_SECRET_ROW_CAP);
        let err = secret.connector_traced(&q, &mut rng).unwrap_err();
        assert_eq!(err, RowCapExceeded { requested: d as u64, used: TM_SECRET_ROW_CAP, cap: TM_SECRET_ROW_CAP });
        assert_eq!(secret.rows_used(), TM_SECRET_ROW_CAP);
        let io_err: io::Error = err.into();
        assert!(io_err.to_string().contains("row cap"));
    }

    /// Durable `TmClientSecret` persists its row count across drop/reopen so restarting the client process
    /// cannot reset the Arora-Ge sample cap.
    #[test]
    fn durable_client_secret_persists_row_cap_across_reopen() {
        let dir = std::env::temp_dir().join(format!("tm-custody-ledger-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let mut rng = Entropy::open().unwrap();
        let d = 256;
        let (_, s_conj) = sample_subring_raw(d, &mut rng);
        let q = vec![1i64; d];
        {
            let sec = TmClientSecret::new_durable(s_conj.clone(), d, &dir).unwrap();
            assert!(sec.is_durable());
            sec.ledger.charge(TM_SECRET_ROW_CAP - d as u64, TM_SECRET_ROW_CAP).unwrap();
            assert!(sec.connector(&q, &mut rng).is_ok());
            assert_eq!(sec.rows_used(), TM_SECRET_ROW_CAP);
        }
        // Re-opening the same secret from disk sees the exhausted cap and refuses encryption.
        let reopened = TmClientSecret::new_durable(s_conj, d, &dir).unwrap();
        assert!(reopened.is_durable());
        assert_eq!(reopened.rows_used(), TM_SECRET_ROW_CAP);
        assert!(reopened.connector(&q, &mut rng).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    /// The cap against the algebraic attacks on the deployed `nsec = 4,608`, ternary connector noise
    /// (degree-3 equations): linearisation needs `C(nsec + 3, 3)` rows; XL at degree `D` multiplies each row by
    /// the `C(nsec + D - 3, D - 3)` monomials of degree `<= D - 3` and needs that many equations per monomial of
    /// degree `<= D`. At the cap no degree below 20 has enough, and degree 20 has `> 2^182` monomials.
    #[test]
    fn row_cap_is_below_the_arora_ge_and_xl_thresholds() {
        let n = nsec_for(256) as u64;
        assert_eq!(n, 4608);
        let cap = (TM_SECRET_ROW_CAP as f64).log2();
        let linearise = log2_binom(n + 3, 3);
        assert!(linearise > cap + 9.0, "linearisation threshold 2^{linearise} vs cap 2^{cap}");
        let first_d = (3u64..)
            .find(|&d| cap + log2_binom(n + d - 3, d - 3) >= log2_binom(n + d, d))
            .unwrap();
        assert!(first_d >= 20, "XL degree {first_d}");
        assert!(log2_binom(n + first_d, first_d) > 182.0);
    }

    /// Hand-dealt lift pads `[pad16, rl_43, bl_43, rk_27, drk_43]` for one value, split over three parties.
    fn deal_lift(rl: u64, bl: u64, rk: u64, rng: &mut Entropy) -> [[u64; 5]; 3] {
        let full = [(rl + (bl << 15)) & 0xffff, rl, bl, rk, (rk << 16) & MASK43];
        let masks = [0xffff, MASK43, MASK43, LOW, MASK43];
        let mut out = [[0u64; 5]; 3];
        for j in 0..5 {
            let a = rng.word() & masks[j];
            let b = rng.word() & masks[j];
            out[0][j] = a;
            out[1][j] = b;
            out[2][j] = full[j].wrapping_sub(a).wrapping_sub(b) & masks[j];
        }
        out
    }

    /// Runs the three lift rounds on biased shares `y` (custodian 0's share already carries `2^51`) and
    /// returns the reconstructed `Z_q` element.
    fn run_lift(y: [u64; 3], rl: u64, bl: u64, rng: &mut Entropy) -> Q {
        let rk = rng.word() & LOW;
        let pads = deal_lift(rl, bl, rk, rng);
        let input = [sub(y[0], BIAS51), y[1], y[2]];
        let r1: Vec<_> = (0..3).map(|i| lift_round1_vec(i, &input[i..i + 1], &pads[i])).collect();
        let z_l = (r1[0].2[0] + r1[1].2[0] + r1[2].2[0]) & 0xffff;
        let dm: Vec<u64> = (0..3).map(|i| lift_round2_vec(i, &r1[i].1, &pads[i], &[z_l])[0]).collect();
        let m = dm[0].wrapping_add(dm[1]).wrapping_add(dm[2]) & MASK43;
        let kpr = (m >> 16) & LOW;
        let out: Vec<Q> = (0..3).map(|i| lift_finish_vec(i, &r1[i].0, &pads[i], &[kpr])[0]).collect();
        out[0].plus(out[1]).plus(out[2])
    }

    fn q_of(u: i128) -> Q {
        Q((u.rem_euclid(DELTA as i128)) as u64, (u.rem_euclid(P as i128)) as u64)
    }

    /// Splits the integer share sum `s` (`0 <= s <= 3 (P - 1)`) into three shares below `P`, putting as
    /// much as possible into the low 54-bit digits (`max_low`) or into the top digits.
    fn split(s: i128, max_low: bool) -> Option<[u64; 3]> {
        let lmask = (1i128 << 54) - 1;
        let low_total = if max_low {
            let cap = (3 * lmask).min(s);
            cap - (cap - s).rem_euclid(1 << 54)
        } else {
            s & lmask
        };
        if low_total < 0 {
            return None;
        }
        let mut t_total = (s - low_total) >> 54;
        let mut low_left = low_total;
        let mut y = [0u64; 3];
        for yi in &mut y {
            let l = low_left.min(lmask);
            let t_cap = if l == 0 { 127 } else { 126 };
            let t = t_total.min(t_cap);
            *yi = ((t << 54) + l) as u64;
            t_total -= t;
            low_left -= l;
        }
        (t_total == 0 && low_left == 0 && y.iter().all(|&v| v < P)).then_some(y)
    }

    #[test]
    fn lift_is_exact_across_its_whole_window() {
        let mut rng = Entropy::open().unwrap();
        let ws = [LIFT_W_MIN, LIFT_W_MIN + 1, -1, 0, 1, 1 << 51, (1 << 51) + 7, LIFT_W_MAX - 1, LIFT_W_MAX];
        let mut checked = 0;
        for &w in &ws {
            let u = w - (1i128 << 51);
            for kappa in 0..4i128 {
                let s = w + kappa * P as i128;
                if s < 0 || s > 3 * (P as i128 - 1) {
                    continue;
                }
                for max_low in [false, true] {
                    let Some(y) = split(s, max_low) else { continue };
                    for (rl, bl) in [(0, 0), (0, 1), ((1 << 15) - 1, 0), ((1 << 15) - 1, 1), (12345, 1)] {
                        assert_eq!(run_lift(y, rl, bl, &mut rng), q_of(u), "w={w} kappa={kappa} y={y:?} pad=({rl},{bl})");
                        checked += 1;
                    }
                }
            }
            // and uniformly random shares of the same value
            for _ in 0..64 {
                let sh = rng.shares(w.rem_euclid(P as i128) as u64);
                let rl = rng.word() & 0x7fff;
                assert_eq!(run_lift(sh, rl, rng.word() & 1, &mut rng), q_of(u), "random split of w={w}");
            }
        }
        assert!(checked > 100, "only {checked} adversarial cases ran");
    }

    #[test]
    fn lift_breaks_one_past_each_edge_of_its_window() {
        let mut rng = Entropy::open().unwrap();
        // lift_wrong_one_past_window_top: w = 32 * 2^54 - 2, wrap count 2
        let u_hi = (32i128 << 54) - 2 - (1 << 51);
        let y_hi = [127u64 << 54, 127u64 << 54, 32u64 << 54];
        assert_eq!(y_hi.iter().map(|&v| v as i128).sum::<i128>(), u_hi + (1 << 51) + 2 * P as i128);
        assert_ne!(run_lift(y_hi, (1 << 15) - 1, 0, &mut rng), q_of(u_hi));
        // lift_wrong_one_past_window_bottom: w = -29 * 2^54 - 4, wrap count 1
        let u_lo = -(29i128 << 54) - 4 - (1 << 51);
        let y_lo = [(96u64 << 54) - 1, (1u64 << 54) - 1, (1u64 << 54) - 1];
        assert_eq!(y_lo.iter().map(|&v| v as i128).sum::<i128>(), u_lo + (1 << 51) + P as i128);
        assert_ne!(run_lift(y_lo, 0, 0, &mut rng), q_of(u_lo));
    }

    /// Hand-dealt rounding pads `[pad_27, r_p61, b_p61]` with `pad = r + 2^26 b`.
    fn deal_round(r: u64, b: u64, rng: &mut Entropy) -> [[u64; 3]; 3] {
        let low = (r + HALF * b) & LOW;
        let (l0, l1) = (rng.word() & LOW, rng.word() & LOW);
        let rs = rng.shares(r);
        let bs = rng.shares(b);
        [
            [l0, rs[0], bs[0]],
            [l1, rs[1], bs[1]],
            [low.wrapping_sub(l0).wrapping_sub(l1) & LOW, rs[2], bs[2]],
        ]
    }

    /// Shares `Δ m + e` over `Z_q`, adds `Δ/4` on custodian 0, and runs `masked` / `extract`.
    fn run_readout(m: i64, e: i64, r: u64, b: u64, rng: &mut Entropy) -> u64 {
        let v = Q::small(DELTA as i64 * m + e);
        let sh = share_q_vec(&[v], rng);
        let x: Vec<Vec<Q>> = (0..3)
            .map(|i| vec![if i == 0 { sh[0][0].plus(Q::small(QUARTER as i64)) } else { sh[i][0] }])
            .collect();
        let pads = deal_round(r, b, rng);
        let z = (0..3).map(|i| masked(&x[i], &pads[i])[0]).sum::<u64>() & LOW;
        (0..3).map(|i| extract(i, &x[i], &pads[i], &[z], INV_DELTA)[0]).fold(0, add)
    }

    #[test]
    fn readout_is_exact_on_its_noise_window_and_breaks_past_it() {
        let mut rng = Entropy::open().unwrap();
        let q = QUARTER as i64;
        let pads = [(0, 0), (0, 1), (HALF - 1, 0), (HALF - 1, 1), (777, 1)];
        for m in [-5_000i64, 0, 1, 99_999] {
            let want = m.rem_euclid(P as i64) as u64;
            for e in [-q, -q + 1, -1, 0, 1, q - 1] {
                for &(r, b) in &pads {
                    assert_eq!(run_readout(m, e, r, b, &mut rng), want, "m={m} e={e} pad=({r},{b})");
                }
            }
            // readout_wrong_for_row_of_2pow17_plus_1_at_d256: e = 2^25 + 256 with pad (2^26 - 1, 0)
            assert_ne!(run_readout(m, q + 256, HALF - 1, 0, &mut rng), want);
            assert_ne!(run_readout(m, q + 1, HALF - 1, 0, &mut rng), want);
            assert_ne!(run_readout(m, -q - 1, 0, 0, &mut rng), want);
        }
    }

    /// The `W0` projection returns minus the `η_0` coefficient of a period-basis element, in both CRT
    /// coordinates, and `1 = -Σ η_w` maps to `1`. This is what makes the readout noise `Σ_j S_ij ε_j` with
    /// `ε_j ∈ {-1, 0, 1}`.
    #[test]
    fn w0_functional_reads_minus_eta0() {
        for w in 0..C127_DEG {
            let mut e = [Q::default(); C127_DEG];
            e[w] = Q::small(1);
            let sl = period_to_slots_q(&e);
            let mut acc = Q::default();
            for (l, &s) in sl.iter().enumerate() {
                acc = acc.plus(Q(C127_W0_D27[l], C127_W0_P61[l]).times(s));
            }
            assert_eq!(acc, Q::small(if w == 0 { -1 } else { 0 }), "W0 on eta_{w}");
        }
        let one = (0..C127_DEG).fold(Q::default(), |a, l| a.plus(Q(C127_W0_D27[l], C127_W0_P61[l])));
        assert_eq!(one, Q::small(1));
    }

    /// End to end over the real connector and contraction: the readout of a state row is exactly
    /// `Δ <S_i, k> + Σ_j S_ij ε_j` for the noise the connector sampled, with `|ε_j| <= 1`. Rows are unit vectors
    /// and mixed unequal rows at the largest admissible entries for `d = 256`, all against one ciphertext.
    #[test]
    fn connector_readout_noise_is_the_row_times_the_client_noise() {
        let mut rng = Entropy::open().unwrap();
        let d = 256;
        let (ny, nsec) = (ny_for(d), nsec_for(d));
        let (s_slots, secret) = sample_subring_secret(d, &mut rng);
        let big = (1i64 << 17) - 1;
        let mut rows: Vec<Vec<i64>> = [0usize, 1, 77, 255]
            .iter()
            .map(|&u| (0..d).map(|j| i64::from(j == u)).collect())
            .collect();
        rows.push((0..d).map(|j| if j % 3 == 0 { -big } else { big - (j as i64 % 1000) }).collect());
        rows.push((0..d).map(|j| ((j * 7919) % 200_001) as i64 - 100_000).collect());
        rows.push((0..d).map(|j| (j as i64 - 128) * 1000).collect());
        while rows.len() < d {
            rows.push(vec![0; d]);
        }
        let k: Vec<i64> = (0..d).map(|j| ((j * 7) % 5) as i64 - 2).collect();
        let (b_l0, a_w, eps) = secret.connector_traced(&k, &mut rng).unwrap();
        assert_eq!(eps.len(), d);
        assert!(eps.iter().all(|e| e.abs() <= 1));
        assert!(eps.iter().any(|&e| e != 0), "all-zero noise would make the identity vacuous");
        let mut matrix = Vec::with_capacity(d * (d + nsec));
        for row in &rows {
            assert!(readout_budget_ok(row));
            let v: Vec<Q> = row.iter().map(|&x| Q::small(x)).collect();
            matrix.extend(v.iter().copied());
            for l in 0..C127_DEG {
                matrix.extend(negacyclic_sparse(&s_slots[l * ny..(l + 1) * ny], &v));
            }
        }
        let got = contract(&matrix, d, nsec, &b_l0, &a_w);
        for (i, row) in rows.iter().enumerate().take(7) {
            let ip: i64 = row.iter().zip(&k).map(|(a, b)| a * b).sum();
            let noise: i64 = row.iter().zip(&eps).map(|(a, e)| a * e).sum();
            assert_eq!(got[i], Q::small(DELTA as i64 * ip + noise), "row {i}");
            if i < 4 {
                let u = [0usize, 1, 77, 255][i];
                assert_eq!(got[i], Q::small(DELTA as i64 * k[u] + eps[u]), "unit row {i} must read eps_{u}");
            }
        }
    }

    #[test]
    fn readout_budget_rejects_the_first_row_past_quarter() {
        let d = 256;
        let edge = vec![(1i64 << 17) - 1; d];
        assert!(readout_budget_ok(&edge));
        let mut over = edge.clone();
        over[0] += 256; // ‖row‖_1 = 2^25 exactly
        assert!(!readout_budget_ok(&over));
        // a per-entry check `|S_ij| < 2^18` (the d = 128 bound) would accept this d = 256 row
        assert!(over.iter().all(|x| x.abs() < 1 << 18));
    }

    /// Solves `v_a ⊙ v_b = Σ_c n_c v_c` over `F_p61` for the period-basis slot vectors and returns the
    /// centred coefficients, or `None` if the system is singular.
    fn structure_constants(omega: &[u64; C127_DEG], a: usize, b: usize) -> Option<Vec<i128>> {
        let n = C127_DEG;
        let col = |c: usize, l: usize| omega[(l + c) % n];
        let mut m: Vec<Vec<u64>> = (0..n)
            .map(|l| {
                let mut r: Vec<u64> = (0..n).map(|c| col(c, l)).collect();
                r.push(mul(col(a, l), col(b, l)));
                r
            })
            .collect();
        for c in 0..n {
            let piv = (c..n).find(|&r| m[r][c] != 0)?;
            m.swap(c, piv);
            let inv = pow(m[c][c], P - 2);
            for x in m[c].iter_mut() {
                *x = mul(*x, inv);
            }
            for r in 0..n {
                if r != c && m[r][c] != 0 {
                    let f = m[r][c];
                    let pivot_row = m[c].clone();
                    for (x, &y) in m[r].iter_mut().zip(&pivot_row) {
                        *x = sub(*x, mul(f, y));
                    }
                }
            }
        }
        Some(m.iter().map(|r| centred(r[n])).collect())
    }

    fn integral_ring_check(omega_p: &[u64; C127_DEG], omega_d: &[u64; C127_DEG]) -> bool {
        for a in 0..C127_DEG {
            for b in a..C127_DEG {
                let Some(nc) = structure_constants(omega_p, a, b) else { return false };
                if nc.iter().any(|x| x.abs() > 7) {
                    return false;
                }
                for l in 0..C127_DEG {
                    let lhs = omega_d[(l + a) % C127_DEG].wrapping_mul(omega_d[(l + b) % C127_DEG]) & LOW;
                    let rhs = nc.iter().enumerate().fold(0u64, |acc, (c, &x)| {
                        acc.wrapping_add((x.rem_euclid(DELTA as i128) as u64).wrapping_mul(omega_d[(l + c) % C127_DEG]))
                    }) & LOW;
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// G1: the two slot tables are the same rank-18 integral ring in both CRT coordinates (small integer
    /// structure constants, shared by `Z_{2^27}` and `F_p61`), the periods sum to `-1`, and corrupting one
    /// entry breaks it.
    #[test]
    fn c127_slot_tables_are_one_integral_ring_in_both_coordinates() {
        assert!(integral_ring_check(&C127_OMEGA_P61, &C127_OMEGA_D27));
        for l in 0..C127_DEG {
            let sp = (0..C127_DEG).fold(0u64, |a, w| add(a, C127_OMEGA_P61[(l + w) % C127_DEG]));
            let sd = (0..C127_DEG).fold(0u64, |a, w| a.wrapping_add(C127_OMEGA_D27[(l + w) % C127_DEG])) & LOW;
            assert_eq!((sp, sd), (P - 1, LOW), "periods must sum to -1 at slot {l}");
        }
        let mut bad_p = C127_OMEGA_P61;
        bad_p[5] = add(bad_p[5], 1);
        assert!(!integral_ring_check(&bad_p, &C127_OMEGA_D27));
        let mut bad_d = C127_OMEGA_D27;
        bad_d[11] = (bad_d[11] + 1) & LOW;
        assert!(!integral_ring_check(&C127_OMEGA_P61, &bad_d));
    }

    /// G1 identification: the `F_p61` table is the index-7 Gaussian-period basis of `Q(ζ_127)`. With `ω` a primitive
    /// 127th root of unity in `F_p61`, `H = <2>` (order 7) and `g` generating `(Z/127)^* / H` (order 18), slot `l` of
    /// period `w` is `Σ_{h ∈ H} ω^{g^{l+w} h}`, which is `C127_OMEGA_P61[(l + w) mod 18]`. Returns the `(ω exponent,
    /// g)` that reproduce the table, if any.
    fn period_basis_witness(omega_p: &[u64; C127_DEG]) -> Option<(u64, u64)> {
        assert_eq!((P - 1) % 127, 0);
        let root = (2u64..).map(|x| pow(x, (P - 1) / 127)).find(|&r| r != 1).unwrap();
        let powers: Vec<u64> = (0..127).scan(1u64, |acc, _| { let v = *acc; *acc = mul(*acc, root); Some(v) }).collect();
        let h: Vec<u64> = (0..7).map(|i| (1u64 << i) % 127).collect();
        let quotient_generators: Vec<u64> = (2..127u64)
            .filter(|&g| {
                // g generates (Z/127)^* / H iff its 18 powers land in 18 distinct cosets of H
                let cosets: std::collections::BTreeSet<u64> = (0..C127_DEG as u64)
                    .map(|k| {
                        let gk = (0..k).fold(1u64, |a, _| a * g % 127);
                        h.iter().map(|&hh| gk * hh % 127).min().unwrap()
                    })
                    .collect();
                cosets.len() == C127_DEG
            })
            .collect();
        assert_eq!(quotient_generators.len(), 6 * 7, "phi(18) generators times |H| lifts");
        for j in 1..127u64 {
            for &g in &quotient_generators {
                let ok = (0..C127_DEG as u64).all(|k| {
                    let gk = (0..k).fold(1u64, |a, _| a * g % 127);
                    let v = h.iter().fold(0u64, |a, &hh| add(a, powers[(j * gk * hh % 127) as usize]));
                    v == omega_p[k as usize]
                });
                if ok {
                    return Some((j, g));
                }
            }
        }
        None
    }

    /// Rank of the circulant slot matrix over `GF(2)`; full rank 18 means the 18 period images are a basis of
    /// `(Z/2^27)^18` (odd determinant).
    fn rank_mod2(omega_d: &[u64; C127_DEG]) -> usize {
        let mut rows: Vec<u32> = (0..C127_DEG)
            .map(|l| (0..C127_DEG).fold(0u32, |a, c| a | (((omega_d[(l + c) % C127_DEG] & 1) as u32) << c)))
            .collect();
        let mut rank = 0;
        for c in 0..C127_DEG {
            if let Some(p) = (rank..C127_DEG).find(|&r| rows[r] >> c & 1 == 1) {
                rows.swap(rank, p);
                for r in 0..C127_DEG {
                    if r != rank && rows[r] >> c & 1 == 1 {
                        rows[r] ^= rows[rank];
                    }
                }
                rank += 1;
            }
        }
        rank
    }

    /// G1 closes on three facts: the `F_p61` table is the conductor-127 index-7 period basis built from first
    /// principles, the `Z/2^27` table is a rank-18 basis satisfying the same integer multiplication table
    /// (`c127_slot_tables_are_one_integral_ring_in_both_coordinates`), and `gcd(2 n_Y, 127) = 1` for every
    /// dimension the code accepts. Negative checks: a perturbed `F_p61` entry has no witness, and a degenerate `Z/2^27`
    /// table loses rank.
    #[test]
    fn c127_tables_are_the_conductor_127_period_ring() {
        period_basis_witness(&C127_OMEGA_P61).expect("F_p61 table is not the C_127^(7) period basis");
        let distinct: std::collections::BTreeSet<u64> = C127_OMEGA_P61.iter().copied().collect();
        assert_eq!(distinct.len(), C127_DEG);
        assert_eq!(rank_mod2(&C127_OMEGA_D27), C127_DEG);
        for d in 1..=512usize {
            let ny = ny_for(d) as u64;
            assert!(ny.is_power_of_two() && ny >= d as u64);
            let (mut a, mut b) = (2 * ny, 127u64);
            while b != 0 {
                (a, b) = (b, a % b);
            }
            assert_eq!(a, 1, "gcd(2 n_Y, 127) at d = {d}");
        }
        let mut bad = C127_OMEGA_P61;
        bad[3] = add(bad[3], 1);
        assert!(period_basis_witness(&bad).is_none());
        // a single period repeated (what g inside H would produce) is not accepted
        assert!(period_basis_witness(&[C127_OMEGA_P61[0]; C127_DEG]).is_none());
        assert!(rank_mod2(&[C127_OMEGA_D27[0]; C127_DEG]) < C127_DEG);
    }

}

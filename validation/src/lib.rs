pub mod biometric;
pub mod custody;
pub mod epoch;
pub mod isolation;
pub mod matrix;
pub mod silent;

use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

pub const P: u64 = (127 << 54) + 1;
pub const TWO_P: u64 = P << 1;
pub const DELTA: u64 = 1 << 27;
pub const LOW: u64 = DELTA - 1;
pub const HALF: u64 = DELTA / 2;
pub const QUARTER: u64 = DELTA / 4;
pub const INV_DELTA: u64 = P - (127u64 << 27);

const MASK54: u64 = (1u64 << 54) - 1;
const MASK61: u64 = (1u64 << 61) - 1;

#[inline(always)]
pub fn add(a: u64, b: u64) -> u64 {
    let v = a + b;
    if v >= P { v - P } else { v }
}

#[inline(always)]
pub fn sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { P - (b - a) }
}

/// Multiplier-free reduction modulo `P = 127 * 2^54 + 1` for `x <= 2 * P^2 - 2 * P`.
#[inline(always)]
pub fn reduce_p61_fast(x: u128) -> u64 {
    let lo = x as u64;
    let c0 = lo & MASK54;
    let c1 = (lo >> 54) & 0x7f;
    let u = (x >> 61) as u64;

    let s = u + c1;
    let t1 = s + (s >> 7);
    let t2 = t1 + (t1 >> 14);
    let t3 = t2 + (t2 >> 28);
    let q_sub = (t3 + (t3 >> 56)) >> 7;

    let q = u + q_sub;
    let r = (s + q_sub) - (q_sub << 7);

    let z = (r << 54) + c0 + TWO_P - q;
    let z1 = if z >= TWO_P { z - TWO_P } else { z };
    if z1 >= P { z1 - P } else { z1 }
}

/// Exact zero-multiplier reduction modulo `P` over all `u128`.
#[inline(always)]
pub fn reduce_p61_u128(x: u128) -> u64 {
    let h = x >> 61;
    let folded = (x & (MASK61 as u128)) + (h << 54) - h;
    reduce_p61_fast(folded)
}

#[inline(always)]
pub fn mul(a: u64, b: u64) -> u64 {
    reduce_p61_fast((a as u128) * (b as u128))
}

/// Lazy 64-MAC dot product over `GF(p61)`.
#[inline]
pub fn dot_p61(a: &[u64], b: &[u64]) -> u64 {
    assert_eq!(a.len(), b.len());
    let mut total = 0u64;
    let mut idx = 0;
    let n = a.len();
    while idx + 64 <= n {
        let mut acc = 0u128;
        for k in 0..64 {
            acc += (a[idx + k] as u128) * (b[idx + k] as u128);
        }
        total = add(total, reduce_p61_u128(acc));
        idx += 64;
    }
    if idx < n {
        let mut acc = 0u128;
        for (&x, &y) in a[idx..].iter().zip(&b[idx..]) {
            acc += (x as u128) * (y as u128);
        }
        total = add(total, reduce_p61_u128(acc));
    }
    total
}

pub fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut v = 1;
    while e > 0 {
        if e & 1 == 1 {
            v = mul(v, a);
        }
        a = mul(a, a);
        e >>= 1;
    }
    v
}

pub struct Entropy(BufReader<File>);
impl Entropy {
    pub fn open() -> io::Result<Self> {
        Ok(Self(BufReader::new(File::open("/dev/urandom")?)))
    }
    pub fn word(&mut self) -> u64 {
        let mut b = [0; 8];
        self.0.read_exact(&mut b).expect("OS entropy");
        u64::from_le_bytes(b)
    }
    pub fn field(&mut self) -> u64 {
        loop {
            let x = self.word() >> 3;
            if x < P {
                return x;
            }
        }
    }
    pub fn shares(&mut self, x: u64) -> [u64; 3] {
        let a = self.field();
        let b = self.field();
        [a, b, sub(sub(x, a), b)]
    }
}
pub fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg)
}
pub fn ensure(ok: bool, msg: &str) -> io::Result<()> {
    if ok { Ok(()) } else { Err(invalid(msg)) }
}

pub fn encode(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|v| v.to_le_bytes()).collect()
}
pub fn decode(bytes: &[u8]) -> io::Result<Vec<u64>> {
    ensure(bytes.len().is_multiple_of(8), "partial word")?;
    Ok(bytes
        .as_chunks::<8>()
        .0
        .iter()
        .map(|&b| u64::from_le_bytes(b))
        .collect())
}
pub fn send(w: &mut impl Write, words: &[u64]) -> io::Result<usize> {
    let mut bytes = Vec::with_capacity(8 + 8 * words.len());
    bytes.extend_from_slice(&(words.len() as u64).to_le_bytes());
    for x in words {
        bytes.extend_from_slice(&x.to_le_bytes());
    }
    w.write_all(&bytes)?;
    Ok(bytes.len())
}
pub fn recv(r: &mut impl Read) -> io::Result<Vec<u64>> {
    let mut len = [0; 8];
    r.read_exact(&mut len)?;
    let n = u64::from_le_bytes(len);
    ensure(n <= 64 * 1024 * 1024, "oversized frame")?;
    let mut bytes = vec![0; n as usize * 8];
    r.read_exact(&mut bytes)?;
    decode(&bytes)
}
// Install a complete record. A process death can leave only the old or new name visible.
pub fn durable(dir: &Path, name: &str, data: &[u8]) -> io::Result<()> {
    let tmp = dir.join(format!("{name}.new"));
    let mut f = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(&tmp)?;
    f.write_all(data)?;
    f.sync_all()?;
    fs::rename(tmp, dir.join(name))?;
    File::open(dir)?.sync_all()
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// How this crate was compiled, as JSON: the rustc arguments cargo resolved (an argv), the effective
/// `-C target-cpu` (the last one, across the `-C x`, `-Cx`, `--codegen x` and `--codegen=x` spellings), any argv
/// token that overrides codegen behind the profile's back (`opt-level`, `debug-assertions`, `target-feature`, or an
/// `@argfile` this parser cannot see into), the target features enabled at compile time and the list probed, the
/// profile's opt-level and debug setting, whether debug assertions are on, and `rustc -V` of the compiler.
/// Arguments passed after `cargo rustc --` never reach the build script and are not seen. Every binary of the
/// crate reports through this.
pub fn buildinfo_json() -> String {
    let argv: Vec<&str> = env!("HFHSS_RESOLVED_RUSTFLAGS").split('\x1f').filter(|t| !t.is_empty()).collect();
    let mut target_cpu = "";
    let mut overrides = Vec::new();
    let mut i = 0;
    while i < argv.len() {
        let t = argv[i];
        if t.starts_with('@') {
            overrides.push(t);
        }
        let opt = if t == "-C" || t == "--codegen" {
            i += 1;
            argv.get(i).copied().unwrap_or("")
        } else if let Some(rest) = t.strip_prefix("--codegen=") {
            rest
        } else {
            t.strip_prefix("-C").unwrap_or("")
        };
        let key = opt.split('=').next().unwrap_or("").replace('_', "-");
        if key == "target-cpu" {
            target_cpu = opt.split_once('=').map_or("", |(_, v)| v);
        } else if ["opt-level", "debug-assertions", "target-feature", "overflow-checks"].contains(&key.as_str()) {
            overrides.push(opt);
        }
        i += 1;
    }
    let (mut features, mut probed) = (Vec::new(), Vec::new());
    macro_rules! feat {
        ($($f:literal),*) => { $(
            probed.push(json_str($f));
            if cfg!(target_feature = $f) { features.push(json_str($f)); }
        )* };
    }
    feat!(
        "sse3", "ssse3", "sse4.1", "sse4.2", "sse4a", "popcnt", "avx", "avx2", "bmi1", "bmi2", "adx", "fma", "f16c",
        "lzcnt", "movbe", "pclmulqdq", "aes", "sha", "avx512f", "avx512dq", "avx512bw", "avx512vl", "avx512cd",
        "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vnni", "avx512bitalg", "avx512vpopcntdq", "avx512bf16",
        "gfni", "vaes", "vpclmulqdq", "neon", "sha2", "sha3", "crc", "dotprod", "fp16", "sve", "sve2"
    );
    let list = |v: &[&str]| v.iter().map(|a| json_str(a)).collect::<Vec<_>>().join(",");
    format!(
        "{{\"arch\":{},\"rustflags\":[{}],\"target_cpu\":{},\"codegen_overrides\":[{}],\"target_features\":[{}],\"probed_features\":[{}],\"opt_level\":{},\"profile_debug\":{},\"debug_assertions\":{},\"rustc\":{}}}",
        json_str(std::env::consts::ARCH),
        list(&argv),
        json_str(target_cpu),
        list(&overrides),
        features.join(","),
        probed.join(","),
        json_str(env!("HFHSS_OPT_LEVEL")),
        json_str(env!("HFHSS_PROFILE_DEBUG")),
        cfg!(debug_assertions),
        json_str(env!("HFHSS_RUSTC_VERSION")),
    )
}

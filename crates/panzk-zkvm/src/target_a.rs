//! Target A: native compilation of the `sha_msg` Pancake program via CakeML (`cake --pancake`).
//!
//! Takes the exact Pancake source corresponding to `PanZk.Zkvm.sliceK k` (`magic`, `length`,
//! `@sha256` FFI call, digest comparison), compiles it to native machine code using `cake --pancake`
//! + a C99 FFI runtime harness (`ffisha256`), executes the resulting native binary on concrete
//! `(Statement, Message)` inputs, and compares the native 64-bit result word and 32-byte digest
//! bit-for-bit against Target B (`panzk-zkvm` succinct ZK proving).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::bundle::{BundleError, CompiledZkvmProgram, HashKind, ProgramStatement, ProgramWitness};
use crate::program::{MAGIC, VAR_RESULT};
use crate::{Message, SliceError, Statement, System};

/// Errors produced by Target A compilation, execution, or dual-target comparison.
#[derive(Debug)]
pub enum TargetAError {
    Io(std::io::Error),
    CakeFailed { status: Option<i32>, stderr: String },
    CcFailed { status: Option<i32>, stderr: String },
    RunFailed { status: Option<i32>, stderr: String },
    ParseOutput(String),
    TargetB(SliceError),
    Bundle(BundleError),
    Mismatch(String),
}

impl From<BundleError> for TargetAError {
    fn from(e: BundleError) -> Self {
        Self::Bundle(e)
    }
}

impl From<std::io::Error> for TargetAError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

impl From<SliceError> for TargetAError {
    fn from(e: SliceError) -> Self {
        Self::TargetB(e)
    }
}

/// Canonical Pancake source for `PanZk.Zkvm.sliceK k` (`8 * k`-byte payload).
///
/// Heap layout at `@base`:
/// - `cell 0` (`+0`): magic word (`"panzkv01"`, `0x3130766b7a6e6170`)
/// - `cell 1` (`+8`): payload byte length (`8 * k`)
/// - `cells 2 .. 2+k` (`+16 .. +16+8k`): payload bytes
/// - `cells 2+k .. 6+k` (`+16+8k .. +48+8k`): 32-byte digest output buffer written by `@sha256`
/// - `cells 6+k .. 10+k` (`+48+8k .. +80+8k`): expected 32-byte public digest
/// - `cell 10+k` (`+80+8k`): 64-bit mismatch word written by `main` (`0` iff all checks pass)
pub fn pancake_source(k: usize) -> String {
    assert!(k >= 1, "payload must be at least 1 word");
    let payload_bytes = 8 * k;
    let dig_off = 16 + payload_bytes;
    let pub_off = dig_off + 32;
    let res_off = pub_off + 32;
    format!(
        "\
fun sha_msg(1 base, 1 d0, 1 d1, 1 d2, 1 d3) {{
  var magic = lds 1 base;
  var len = lds 1 (base + 8);
  @sha256(base + 16, {payload_bytes}, base + {dig_off}, 32);
  var h0 = lds 1 (base + {dig_off});
  var h1 = lds 1 (base + {dig1});
  var h2 = lds 1 (base + {dig2});
  var h3 = lds 1 (base + {dig3});
  var res = (magic ^ {MAGIC}) | (len ^ {payload_bytes}) | (h0 ^ d0) | (h1 ^ d1) | (h2 ^ d2) | (h3 ^ d3);
  return res;
}}

fun main() {{
  var base = @base;
  var d0 = lds 1 (base + {pub_off});
  var d1 = lds 1 (base + {pub1});
  var d2 = lds 1 (base + {pub2});
  var d3 = lds 1 (base + {pub3});
  var res = sha_msg(base, d0, d1, d2, d3);
  st (base + {res_off}), res;
  return 0;
}}
",
        dig1 = dig_off + 8,
        dig2 = dig_off + 16,
        dig3 = dig_off + 24,
        pub1 = pub_off + 8,
        pub2 = pub_off + 16,
        pub3 = pub_off + 24,
    )
}

/// Self-contained C99 FFI runtime harness for the compiled Pancake `sha_msg` binary.
///
/// Implements `ffisha256` (FIPS 180-4 SHA-256), `cml_clear`, `cml_exit`, and a `main` driver that
/// loads `(magic_hex, length_dec, payload_hex, expected_digest_hex)` from CLI arguments into
/// `cml_heap`, invokes `cml_main()`, and prints `result=0x<16-hex> digest=<64-hex>`.
pub fn c_harness_source(k: usize) -> String {
    assert!(k >= 1, "payload must be at least 1 word");
    let payload_bytes = 8 * k;
    let dig_cell = 2 + k;
    let pub_cell = 6 + k;
    let res_cell = 10 + k;
    format!(
        r#"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

static const uint32_t SHA_K[64] = {{
  0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
  0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
  0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
  0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
  0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
  0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
  0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
  0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
}};

static inline uint32_t rotr32(uint32_t x, unsigned n) {{ return (x >> n) | (x << (32 - n)); }}

static void sha256_compute(const uint8_t *msg, size_t len, uint8_t out[32]) {{
  uint32_t h[8] = {{
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
  }};
  size_t padded_len = ((len + 9 + 63) / 64) * 64;
  uint8_t *buf = (uint8_t *)calloc(padded_len, 1);
  if (!buf) exit(97);
  memcpy(buf, msg, len);
  buf[len] = 0x80;
  uint64_t bit_len = (uint64_t)len * 8;
  for (int i = 0; i < 8; i++) buf[padded_len - 1 - i] = (uint8_t)(bit_len >> (8 * i));
  for (size_t off = 0; off < padded_len; off += 64) {{
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {{
      w[i] = ((uint32_t)buf[off + 4*i] << 24) | ((uint32_t)buf[off + 4*i + 1] << 16) |
             ((uint32_t)buf[off + 4*i + 2] << 8) | (uint32_t)buf[off + 4*i + 3];
    }}
    for (int i = 16; i < 64; i++) {{
      uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
      uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
      w[i] = w[i-16] + s0 + w[i-7] + s1;
    }}
    uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hh=h[7];
    for (int i = 0; i < 64; i++) {{
      uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
      uint32_t ch = (e & f) ^ ((~e) & g);
      uint32_t t1 = hh + S1 + ch + SHA_K[i] + w[i];
      uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
      uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
      uint32_t t2 = S0 + maj;
      hh = g; g = f; f = e; e = d + t1;
      d = c; c = b; b = a; a = t1 + t2;
    }}
    h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
  }}
  free(buf);
  for (int i = 0; i < 8; i++) {{
    out[4*i]   = (uint8_t)(h[i] >> 24);
    out[4*i+1] = (uint8_t)(h[i] >> 16);
    out[4*i+2] = (uint8_t)(h[i] >> 8);
    out[4*i+3] = (uint8_t)(h[i]);
  }}
}}

static int hex_nibble(char c) {{
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}}

static int parse_hex(const char *hex, uint8_t *dst, size_t nbytes) {{
  if (strlen(hex) != 2 * nbytes) return -1;
  for (size_t i = 0; i < nbytes; i++) {{
    int hi = hex_nibble(hex[2*i]);
    int lo = hex_nibble(hex[2*i + 1]);
    if (hi < 0 || lo < 0) return -1;
    dst[i] = (uint8_t)((hi << 4) | lo);
  }}
  return 0;
}}

void ffisha256(unsigned char *c, long clen, unsigned char *a, long alen) {{
  if (clen < 0 || alen < 32) exit(99);
  sha256_compute(c, (size_t)clen, a);
}}

static uint64_t *g_heap = NULL;

void cml_clear(void) {{}}

void cml_exit(int arg) {{
  printf("result=0x%016lx digest=", (unsigned long)g_heap[{res_cell}]);
  const uint8_t *dig = (const uint8_t *)&g_heap[{dig_cell}];
  for (int i = 0; i < 32; i++) printf("%02x", dig[i]);
  printf("\n");
  fflush(stdout);
  exit(arg);
}}

int main(int argc, char **argv) {{
  if (argc != 5) {{
    fprintf(stderr, "usage: sha_msg <magic_hex> <len_dec> <payload_hex> <expected_digest_hex>\n");
    return 2;
  }}
  size_t heap_sz = 1024 * 1024;
  size_t stack_sz = 1024 * 1024;
  uint8_t *mem = (uint8_t *)aligned_alloc(4096, heap_sz + stack_sz);
  if (!mem) return 3;
  memset(mem, 0, heap_sz + stack_sz);
  g_heap = (uint64_t *)mem;

  g_heap[0] = strtoull(argv[1], NULL, 16);
  g_heap[1] = strtoull(argv[2], NULL, 10);
  if (parse_hex(argv[3], (uint8_t *)&g_heap[2], {payload_bytes}) != 0) {{
    fprintf(stderr, "invalid payload hex (expected {payload_bytes} bytes)\n");
    return 4;
  }}
  if (parse_hex(argv[4], (uint8_t *)&g_heap[{pub_cell}], 32) != 0) {{
    fprintf(stderr, "invalid expected digest hex (expected 32 bytes)\n");
    return 5;
  }}
  g_heap[{res_cell}] = 0xffffffffffffffffULL;

  cml_heap = mem;
  cml_stack = mem + heap_sz;
  cml_stackend = mem + heap_sz + stack_sz;
  cml_main();
  return 0;
}}
"#
    )
}

/// Configuration for invoking CakeML's `cake --pancake` compiler and a host C linker.
#[derive(Clone, Debug)]
pub struct TargetACompiler {
    pub cake_bin: PathBuf,
    pub cc_bin: PathBuf,
    pub target: String,
}

impl TargetACompiler {
    pub fn new(cake_bin: impl Into<PathBuf>, cc_bin: impl Into<PathBuf>, target: impl Into<String>) -> Self {
        Self { cake_bin: cake_bin.into(), cc_bin: cc_bin.into(), target: target.into() }
    }

    /// Construct from `CAKE_BIN` (required), `CC` (default `"cc"`), and `CAKE_TARGET` (default `"x64"`).
    pub fn from_env() -> Option<Self> {
        let cake_bin = std::env::var_os("CAKE_BIN")?;
        let cc_bin = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
        let target = std::env::var("CAKE_TARGET").unwrap_or_else(|_| "x64".into());
        Some(Self::new(cake_bin, cc_bin, target))
    }

    /// Compile `pancake_source(k)` via `cake --pancake --target=<target>` and link with `c_harness_source(k)`.
    pub fn compile(&self, k: usize, work_dir: &Path) -> Result<TargetABinary, TargetAError> {
        fs::create_dir_all(work_dir)?;
        let pnk_path = work_dir.join(format!("sha_msg_k{k}.pnk"));
        let asm_path = work_dir.join(format!("sha_msg_k{k}.S"));
        let c_path = work_dir.join(format!("harness_k{k}.c"));
        let bin_path = work_dir.join(format!("sha_msg_k{k}"));

        let src = pancake_source(k);
        let c_src = c_harness_source(k);
        fs::write(&pnk_path, &src)?;
        fs::write(&c_path, &c_src)?;

        let t0 = Instant::now();
        let pnk_file = fs::File::open(&pnk_path)?;
        let cake_out = Command::new(&self.cake_bin)
            .arg("--pancake")
            .arg(format!("--target={}", self.target))
            .stdin(pnk_file)
            .output()?;
        if !cake_out.status.success() {
            return Err(TargetAError::CakeFailed {
                status: cake_out.status.code(),
                stderr: String::from_utf8_lossy(&cake_out.stderr).into_owned(),
            });
        }
        let cake_time = t0.elapsed();
        let asm_lines = cake_out.stdout.iter().filter(|&&b| b == b'\n').count();
        fs::write(&asm_path, &cake_out.stdout)?;

        let t1 = Instant::now();
        let cc_out = Command::new(&self.cc_bin)
            .args(["-O2", "-no-pie", "-o"])
            .arg(&bin_path)
            .arg(&asm_path)
            .arg(&c_path)
            .output()?;
        if !cc_out.status.success() {
            return Err(TargetAError::CcFailed {
                status: cc_out.status.code(),
                stderr: String::from_utf8_lossy(&cc_out.stderr).into_owned(),
            });
        }
        let link_time = t1.elapsed();
        let binary_bytes = fs::metadata(&bin_path)?.len();

        Ok(TargetABinary {
            k,
            bin_path,
            asm_path,
            asm_lines,
            binary_bytes,
            cake_time,
            link_time,
        })
    }
}

/// A compiled native Target A executable produced by `cake --pancake` + `cc`.
#[derive(Clone, Debug)]
pub struct TargetABinary {
    pub k: usize,
    pub bin_path: PathBuf,
    pub asm_path: PathBuf,
    pub asm_lines: usize,
    pub binary_bytes: u64,
    pub cake_time: Duration,
    pub link_time: Duration,
}

/// Output of running a compiled native Target A executable on one `(Statement, Message)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetAOutput {
    pub result_word: u64,
    pub digest: [u8; 32],
    pub wall_time: Duration,
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

fn decode_hex_32(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

impl TargetABinary {
    /// Execute the native x86-64 binary on `(stmt, msg)`.
    pub fn run(&self, stmt: &Statement, msg: &Message) -> Result<TargetAOutput, TargetAError> {
        let t0 = Instant::now();
        let out = Command::new(&self.bin_path)
            .arg(format!("{:016x}", msg.magic))
            .arg(msg.length.to_string())
            .arg(encode_hex(&msg.payload))
            .arg(encode_hex(&stmt.digest))
            .output()?;
        let wall_time = t0.elapsed();
        if !out.status.success() {
            return Err(TargetAError::RunFailed {
                status: out.status.code(),
                stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            });
        }
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut parts = stdout.split_whitespace();
        let res_tok = parts
            .next()
            .and_then(|s| s.strip_prefix("result=0x"))
            .ok_or_else(|| TargetAError::ParseOutput(stdout.as_ref().to_owned()))?;
        let dig_tok = parts
            .next()
            .and_then(|s| s.strip_prefix("digest="))
            .ok_or_else(|| TargetAError::ParseOutput(stdout.as_ref().to_owned()))?;
        let result_word = u64::from_str_radix(res_tok, 16)
            .map_err(|e| TargetAError::ParseOutput(format!("bad result hex: {e}")))?;
        let digest = decode_hex_32(dig_tok)
            .ok_or_else(|| TargetAError::ParseOutput(format!("bad digest hex: {dig_tok}")))?;
        Ok(TargetAOutput { result_word, digest, wall_time })
    }
}

/// Summary of verifying Target A (native machine code) and Target B (succinct ZK proof) on the
/// exact same Pancake program and inputs.
#[derive(Clone, Debug)]
pub struct DualTargetReport {
    pub k: usize,
    pub target_a_result: u64,
    pub target_b_result: u64,
    pub target_a_digest: [u8; 32],
    pub target_b_digest: [u8; 32],
    pub proof_bytes: Option<usize>,
    pub target_a_exec: Duration,
    pub target_b_wire: Duration,
    pub target_b_prove: Option<Duration>,
    pub target_b_verify: Option<Duration>,
}

/// Run BOTH Target A (`bin`) and Target B (`system`) on `(stmt, msg)`, verifying bit-for-bit
/// agreement on `result_word` and `digest`, and proving + verifying Target B whenever accepted
/// (or confirming Target B refuses with `WitnessMismatch` whenever rejected).
pub fn verify_dual_target(
    system: &System,
    bin: &TargetABinary,
    stmt: &Statement,
    msg: &Message,
    seed: [u8; 32],
) -> Result<DualTargetReport, TargetAError> {
    let a = bin.run(stmt, msg)?;

    let t_w = Instant::now();
    let trace = system.trace(msg)?;
    let input = system.input_words(stmt, &trace);
    let wires = system.wires(&input);
    let outputs = system.output_words(&wires);
    let target_b_wire = t_w.elapsed();

    let target_b_result = outputs[VAR_RESULT];
    let target_b_digest = dsig_realcrypto::sha256::sha256(&msg.payload);

    if a.result_word != target_b_result {
        return Err(TargetAError::Mismatch(format!(
            "result word mismatch: Target A = {:#018x}, Target B = {:#018x}",
            a.result_word, target_b_result
        )));
    }
    if a.digest != target_b_digest {
        return Err(TargetAError::Mismatch(format!(
            "digest mismatch: Target A = {}, Target B = {}",
            encode_hex(&a.digest),
            encode_hex(&target_b_digest)
        )));
    }

    let (proof_bytes, target_b_prove, target_b_verify) = if a.result_word == 0 {
        if system.is_zero_knowledge() {
            let tp = Instant::now();
            let proof = system.zk_prove(stmt, msg, seed)?;
            let prove_d = tp.elapsed();
            let tv = Instant::now();
            system.zk_verify(stmt, &proof)?;
            let verify_d = tv.elapsed();
            (Some(proof.byte_len().0), Some(prove_d), Some(verify_d))
        } else {
            let tp = Instant::now();
            let proof = system.prove(stmt, msg, seed)?;
            let prove_d = tp.elapsed();
            let tv = Instant::now();
            system.verify(stmt, &proof)?;
            let verify_d = tv.elapsed();
            (Some(proof.byte_len().0), Some(prove_d), Some(verify_d))
        }
    } else {
        let refused = if system.is_zero_knowledge() {
            matches!(system.zk_prove(stmt, msg, seed), Err(SliceError::WitnessMismatch(_)))
        } else {
            matches!(system.prove(stmt, msg, seed), Err(SliceError::WitnessMismatch(_)))
        };
        if !refused {
            return Err(TargetAError::Mismatch(
                "Target A rejected (nonzero result) but Target B did not return WitnessMismatch".into(),
            ));
        }
        (None, None, None)
    };

    Ok(DualTargetReport {
        k: bin.k,
        target_a_result: a.result_word,
        target_b_result,
        target_a_digest: a.digest,
        target_b_digest,
        proof_bytes,
        target_a_exec: a.wall_time,
        target_b_wire,
        target_b_prove,
        target_b_verify,
    })
}

// ---------------------------------------------------------------------------
// Target A Pancake sources, C99 harnesses, and runners for AngelicCert primitives
// ---------------------------------------------------------------------------

/// Canonical Pancake source for `AngelicCert.u256RecordAddStmt` (exact 4-limb ripple-carry `u256`
/// addition over heap words, writing computed sum at cells `13..16`, carry at cell `17`, and
/// mismatch word at cell `18`).
pub fn u256_add_pancake_source() -> String {
    let mut body = String::from(
        "\
fun u256_add_check(1 base) {
  var c = 0;
  var err = 0;
",
    );
    for i in 0..4 {
        let a_off = 8 * i;
        let b_off = 32 + 8 * i;
        let exp_off = 64 + 8 * i;
        let out_off = 104 + 8 * i;
        body.push_str(&format!(
            "\
  var a{i} = lds 1 (base + {a_off});
  var b{i} = lds 1 (base + {b_off});
  var ab{i} = a{i} + b{i};
  var c1_{i} = 0;
  if ab{i} <+ a{i} {{ c1_{i} = 1; }}
  var s{i} = ab{i} + c;
  var c2_{i} = 0;
  if s{i} <+ ab{i} {{ c2_{i} = 1; }}
  c = c1_{i} | c2_{i};
  st (base + {out_off}), s{i};
  var e{i} = lds 1 (base + {exp_off});
  err = err | (s{i} ^ e{i});
"
        ));
    }
    body.push_str(
        "\
  st (base + 136), c;
  var exp_c = lds 1 (base + 96);
  err = err | (c ^ exp_c);
  return err;
}

fun main() {
  var base = @base;
  var res = u256_add_check(base);
  st (base + 144), res;
  return 0;
}
",
    );
    body
}

/// Canonical Pancake source for `AngelicCert.farkasCheckStmt` (angelic `@farkas_cert` linear
/// infeasibility checker with explicit `y_i < 2^16` range guard, `y^T A = 0`, and signed
/// `y^T b < 0`).
pub fn farkas_cert_pancake_source(a: &[Vec<i64>], b: &[i64]) -> String {
    let m = b.len();
    let n = a.first().map_or(0, Vec::len);
    let res_off = 8 * m;
    let mut src = String::from(
        "\
fun farkas_check(1 base) {
  var err = 0;
",
    );
    for i in 0..m {
        let off = 8 * i;
        src.push_str(&format!(
            "\
  var y{i} = lds 1 (base + {off});
  var ok{i} = 0;
  if y{i} <+ 65536 {{ ok{i} = 1; }}
  err = err | (ok{i} ^ 1);
"
        ));
    }
    for j in 0..n {
        src.push_str(&format!("  var col{j} = 0;\n"));
        for i in 0..m {
            let c = a[i][j];
            if c > 0 {
                src.push_str(&format!("  col{j} = col{j} + (y{i} * {c});\n"));
            } else if c < 0 {
                let pos = -c;
                src.push_str(&format!("  col{j} = col{j} - (y{i} * {pos});\n"));
            }
        }
        src.push_str(&format!("  err = err | col{j};\n"));
    }
    src.push_str("  var rhs = 0;\n");
    for i in 0..m {
        let c = b[i];
        if c > 0 {
            src.push_str(&format!("  rhs = rhs + (y{i} * {c});\n"));
        } else if c < 0 {
            let pos = -c;
            src.push_str(&format!("  rhs = rhs - (y{i} * {pos});\n"));
        }
    }
    src.push_str(
        "\
  var neg = 0;
  if rhs < 0 { neg = 1; }
  err = err | (neg ^ 1);
  return err;
}

fun main() {
  var base = @base;
  var res = farkas_check(base);
",
    );
    src.push_str(&format!("  st (base + {res_off}), res;\n  return 0;\n}}\n"));
    src
}

/// Canonical Pancake source for `AngelicCert.merkleVerifyProg (.sha256 64) depth`:
/// branchless constant-time conditional swap + `@sha256` FFI per level + root equality check!
pub fn merkle_verify_pancake_source(depth: usize) -> String {
    assert!(depth >= 1, "Merkle depth must be >= 1");
    let dir_base = 16 + 4 * depth;
    let res_off = 8 * (16 + 5 * depth);
    let mut src = String::from(
        "\
fun merkle_verify(1 base) {
  var err = 0;
",
    );
    for d in 0..depth {
        let dir_off = 8 * (dir_base + d);
        let sib_base = 8 * (16 + 4 * d);
        src.push_str(&format!(
            "\
  var dir_{d} = lds 1 (base + {dir_off});
  err = err | (dir_{d} >>> 1);
  var mask_{d} = 0 - dir_{d};
"
        ));
        for k in 0..4 {
            let c_off = 8 * k;
            let s_off = sib_base + 8 * k;
            let l_off = 32 + 8 * k;
            let r_off = 64 + 8 * k;
            src.push_str(&format!(
                "\
  var c_{d}_{k} = lds 1 (base + {c_off});
  var s_{d}_{k} = lds 1 (base + {s_off});
  var m_{d}_{k} = (c_{d}_{k} ^ s_{d}_{k}) & mask_{d};
  st (base + {l_off}), (c_{d}_{k} ^ m_{d}_{k});
  st (base + {r_off}), (s_{d}_{k} ^ m_{d}_{k});
"
            ));
        }
        src.push_str("  @sha256(base + 32, 64, base, 32);\n");
    }
    for k in 0..4 {
        let c_off = 8 * k;
        let r_off = 96 + 8 * k;
        src.push_str(&format!(
            "\
  var f_{k} = lds 1 (base + {c_off});
  var p_{k} = lds 1 (base + {r_off});
  err = err | (f_{k} ^ p_{k});
"
        ));
    }
    src.push_str(&format!(
        "\
  return err;
}}

fun main() {{
  var base = @base;
  var res = merkle_verify(base);
  st (base + {res_off}), res;
  return 0;
}}
"
    ));
    src
}

fn c_generic_heap_harness(
    in_cells: usize,
    res_cell: usize,
    out_start_cell: usize,
    out_words: usize,
    with_sha256: bool,
) -> String {
    let sha_block = if with_sha256 {
        r#"static const uint32_t SHA_K[64] = {
  0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
  0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
  0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
  0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
  0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
  0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
  0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
  0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};
static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }
static void sha256_compute(const uint8_t *msg, size_t len, uint8_t out[32]) {
  uint32_t h[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
  };
  size_t padded_len = ((len + 9 + 63) / 64) * 64;
  uint8_t *buf = (uint8_t *)calloc(padded_len, 1);
  if (!buf) exit(97);
  memcpy(buf, msg, len);
  buf[len] = 0x80;
  uint64_t bit_len = (uint64_t)len * 8;
  for (int i = 0; i < 8; i++) buf[padded_len - 1 - i] = (uint8_t)(bit_len >> (8 * i));
  for (size_t off = 0; off < padded_len; off += 64) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
      w[i] = ((uint32_t)buf[off + 4*i] << 24) | ((uint32_t)buf[off + 4*i + 1] << 16) |
             ((uint32_t)buf[off + 4*i + 2] << 8) | (uint32_t)buf[off + 4*i + 3];
    }
    for (int i = 16; i < 64; i++) {
      uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
      uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
      w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hh=h[7];
    for (int i = 0; i < 64; i++) {
      uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
      uint32_t ch = (e & f) ^ ((~e) & g);
      uint32_t t1 = hh + S1 + ch + SHA_K[i] + w[i];
      uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
      uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
      uint32_t t2 = S0 + maj;
      hh = g; g = f; f = e; e = d + t1;
      d = c; c = b; b = a; a = t1 + t2;
    }
    h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
  }
  free(buf);
  for (int i = 0; i < 8; i++) {
    out[4*i]   = (uint8_t)(h[i] >> 24);
    out[4*i+1] = (uint8_t)(h[i] >> 16);
    out[4*i+2] = (uint8_t)(h[i] >> 8);
    out[4*i+3] = (uint8_t)(h[i]);
  }
}
void ffisha256(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen < 0 || alen < 32) exit(99);
  sha256_compute(c, (size_t)clen, a);
}
"#
    } else {
        ""
    };
    format!(
        r#"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

{sha_block}

static uint64_t *g_heap = NULL;
void cml_clear(void) {{}}
void cml_exit(int arg) {{
  printf("result=0x%016lx", (unsigned long)g_heap[{res_cell}]);
  for (size_t i = 0; i < {out_words}; i++) {{
    printf(" out%zu=0x%016lx", i, (unsigned long)g_heap[{out_start_cell} + i]);
  }}
  printf("\n");
  fflush(stdout);
  exit(arg);
}}

int main(int argc, char **argv) {{
  if (argc != 1 + {in_cells}) {{
    fprintf(stderr, "expected {in_cells} hex u64 args, got %d\n", argc - 1);
    return 2;
  }}
  size_t heap_sz = 1024 * 1024;
  size_t stack_sz = 1024 * 1024;
  uint8_t *mem = (uint8_t *)aligned_alloc(4096, heap_sz + stack_sz);
  if (!mem) return 3;
  memset(mem, 0, heap_sz + stack_sz);
  g_heap = (uint64_t *)mem;
  for (size_t i = 0; i < {in_cells}; i++) {{
    g_heap[i] = strtoull(argv[1 + i], NULL, 16);
  }}
  g_heap[{res_cell}] = 0xffffffffffffffffULL;
  cml_heap = mem;
  cml_stack = mem + heap_sz;
  cml_stackend = mem + heap_sz + stack_sz;
  cml_main();
  return 0;
}}
"#
    )
}

/// Generic native Target A binary compiled from any Pancake program + word-slice heap harness.
#[derive(Clone, Debug)]
pub struct GenericTargetABinary {
    pub name: String,
    pub bin_path: PathBuf,
    pub asm_path: PathBuf,
    pub asm_lines: usize,
    pub binary_bytes: u64,
    pub cake_time: Duration,
    pub link_time: Duration,
    pub in_cells: usize,
    pub out_words: usize,
}

/// Output of running a [`GenericTargetABinary`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericTargetAOutput {
    pub result_word: u64,
    pub out_words: Vec<u64>,
    pub wall_time: Duration,
}

impl GenericTargetABinary {
    pub fn run(&self, heap_in_words: &[u64]) -> Result<GenericTargetAOutput, TargetAError> {
        if heap_in_words.len() != self.in_cells {
            return Err(TargetAError::Mismatch(format!(
                "{} expects {} input cells, got {}",
                self.name,
                self.in_cells,
                heap_in_words.len()
            )));
        }
        let t0 = Instant::now();
        let mut cmd = Command::new(&self.bin_path);
        for &w in heap_in_words {
            cmd.arg(format!("{w:016x}"));
        }
        let out = cmd.output()?;
        let wall_time = t0.elapsed();
        if !out.status.success() {
            return Err(TargetAError::RunFailed {
                status: out.status.code(),
                stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            });
        }
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut parts = stdout.split_whitespace();
        let res_tok = parts
            .next()
            .and_then(|s| s.strip_prefix("result=0x"))
            .ok_or_else(|| TargetAError::ParseOutput(stdout.as_ref().to_owned()))?;
        let result_word = u64::from_str_radix(res_tok, 16)
            .map_err(|e| TargetAError::ParseOutput(format!("bad result hex: {e}")))?;
        let mut out_words = Vec::with_capacity(self.out_words);
        for i in 0..self.out_words {
            let prefix = format!("out{i}=0x");
            let tok = parts
                .next()
                .and_then(|s| s.strip_prefix(&prefix))
                .ok_or_else(|| TargetAError::ParseOutput(stdout.as_ref().to_owned()))?;
            let w = u64::from_str_radix(tok, 16)
                .map_err(|e| TargetAError::ParseOutput(format!("bad out{i} hex: {e}")))?;
            out_words.push(w);
        }
        Ok(GenericTargetAOutput { result_word, out_words, wall_time })
    }
}

impl TargetACompiler {
    /// Compile an arbitrary Pancake program + word-slice C99 harness via `cake --pancake` + `cc`.
    pub fn compile_generic(
        &self,
        name: &str,
        pnk_src: &str,
        in_cells: usize,
        res_cell: usize,
        out_start_cell: usize,
        out_words: usize,
        with_sha256: bool,
        work_dir: &Path,
    ) -> Result<GenericTargetABinary, TargetAError> {
        fs::create_dir_all(work_dir)?;
        let pnk_path = work_dir.join(format!("{name}.pnk"));
        let asm_path = work_dir.join(format!("{name}.S"));
        let c_path = work_dir.join(format!("{name}_harness.c"));
        let bin_path = work_dir.join(name);

        let c_src = c_generic_heap_harness(in_cells, res_cell, out_start_cell, out_words, with_sha256);
        fs::write(&pnk_path, pnk_src)?;
        fs::write(&c_path, &c_src)?;

        let t0 = Instant::now();
        let pnk_file = fs::File::open(&pnk_path)?;
        let cake_out = Command::new(&self.cake_bin)
            .arg("--pancake")
            .arg(format!("--target={}", self.target))
            .stdin(pnk_file)
            .output()?;
        if !cake_out.status.success() {
            return Err(TargetAError::CakeFailed {
                status: cake_out.status.code(),
                stderr: String::from_utf8_lossy(&cake_out.stderr).into_owned(),
            });
        }
        let cake_time = t0.elapsed();
        let asm_lines = cake_out.stdout.iter().filter(|&&b| b == b'\n').count();
        fs::write(&asm_path, &cake_out.stdout)?;

        let t1 = Instant::now();
        let cc_out = Command::new(&self.cc_bin)
            .args(["-O2", "-no-pie", "-o"])
            .arg(&bin_path)
            .arg(&asm_path)
            .arg(&c_path)
            .output()?;
        if !cc_out.status.success() {
            return Err(TargetAError::CcFailed {
                status: cc_out.status.code(),
                stderr: String::from_utf8_lossy(&cc_out.stderr).into_owned(),
            });
        }
        let link_time = t1.elapsed();
        let binary_bytes = fs::metadata(&bin_path)?.len();
        Ok(GenericTargetABinary {
            name: name.to_owned(),
            bin_path,
            asm_path,
            asm_lines,
            binary_bytes,
            cake_time,
            link_time,
            in_cells,
            out_words,
        })
    }

    /// Compile `u256_add_pancake_source()` to native machine code (`13` input cells, `5` outputs:
    /// `sum[0..4]` + `carry`, mismatch word at cell `18`).
    pub fn compile_u256_add(&self, work_dir: &Path) -> Result<GenericTargetABinary, TargetAError> {
        self.compile_generic("u256_add", &u256_add_pancake_source(), 13, 18, 13, 5, false, work_dir)
    }

    /// Compile `farkas_cert_pancake_source(a, b)` to native machine code (`m` witness cells,
    /// mismatch word at cell `m`).
    pub fn compile_farkas_cert(
        &self,
        a: &[Vec<i64>],
        b: &[i64],
        work_dir: &Path,
    ) -> Result<GenericTargetABinary, TargetAError> {
        let m = b.len();
        let src = farkas_cert_pancake_source(a, b);
        self.compile_generic(&format!("farkas_m{m}"), &src, m, m, 0, 0, false, work_dir)
    }

    /// Compile `merkle_verify_pancake_source(depth)` with `@sha256` FFI to native machine code
    /// (`16 + 5*depth` input cells, `4` computed root output words at cells `0..3`, mismatch word
    /// at cell `16 + 5*depth`).
    pub fn compile_merkle_verify(
        &self,
        depth: usize,
        work_dir: &Path,
    ) -> Result<GenericTargetABinary, TargetAError> {
        let cells = 16 + 5 * depth;
        let src = merkle_verify_pancake_source(depth);
        self.compile_generic(&format!("merkle_d{depth}"), &src, cells, cells, 0, 4, true, work_dir)
    }

    /// Compile any Lean-emitted `ProgramBundle` (`.pnk` + `WiringSpec`) via `cake --pancake` + C99
    /// harness with automatic `ffisha256` and/or `ffiblake3` shims, exposing all `cells_used` final
    /// RAM words for bit-exact Target A <-> Target B memory parity checks.
    pub fn compile_bundle(
        &self,
        prog: &CompiledZkvmProgram,
        pnk_src: &str,
        work_dir: &Path,
    ) -> Result<GenericTargetABinary, TargetAError> {
        let sp = prog.spec();
        let with_sha256 = sp.hash_calls.iter().any(|hc| matches!(hc.kind, HashKind::Sha256 { .. }));
        let with_blake3 = sp.hash_calls.iter().any(|hc| matches!(hc.kind, HashKind::Blake3 { .. }));
        let arg_words = sp.pub_inputs.len() + sp.sec_inputs.len();
        let res_cell = sp.cells_used + arg_words;
        let cli_args = sp.input_cells + arg_words;

        fs::create_dir_all(work_dir)?;
        let name = &sp.name;
        let pnk_path = work_dir.join(format!("{name}.pnk"));
        let asm_path = work_dir.join(format!("{name}.S"));
        let c_path = work_dir.join(format!("{name}_harness.c"));
        let bin_path = work_dir.join(name);

        let c_src = c_bundle_heap_harness(
            sp.input_cells,
            sp.cells_used,
            arg_words,
            res_cell,
            with_sha256,
            with_blake3,
        );
        fs::write(&pnk_path, pnk_src)?;
        fs::write(&c_path, &c_src)?;

        let t0 = Instant::now();
        let pnk_file = fs::File::open(&pnk_path)?;
        let cake_out = Command::new(&self.cake_bin)
            .arg("--pancake")
            .arg(format!("--target={}", self.target))
            .stdin(pnk_file)
            .output()?;
        if !cake_out.status.success() {
            return Err(TargetAError::CakeFailed {
                status: cake_out.status.code(),
                stderr: String::from_utf8_lossy(&cake_out.stderr).into_owned(),
            });
        }
        let cake_time = t0.elapsed();
        let asm_lines = cake_out.stdout.iter().filter(|&&b| b == b'\n').count();
        fs::write(&asm_path, &cake_out.stdout)?;

        let t1 = Instant::now();
        let cc_out = Command::new(&self.cc_bin)
            .args(["-O2", "-no-pie", "-o"])
            .arg(&bin_path)
            .arg(&asm_path)
            .arg(&c_path)
            .output()?;
        if !cc_out.status.success() {
            return Err(TargetAError::CcFailed {
                status: cc_out.status.code(),
                stderr: String::from_utf8_lossy(&cc_out.stderr).into_owned(),
            });
        }
        let link_time = t1.elapsed();
        let binary_bytes = fs::metadata(&bin_path)?.len();
        Ok(GenericTargetABinary {
            name: name.to_owned(),
            bin_path,
            asm_path,
            asm_lines,
            binary_bytes,
            cake_time,
            link_time,
            in_cells: cli_args,
            out_words: sp.cells_used,
        })
    }
}

fn c_bundle_heap_harness(
    input_cells: usize,
    cells_used: usize,
    arg_words: usize,
    res_cell: usize,
    with_sha256: bool,
    with_blake3: bool,
) -> String {
    let sha_block = if with_sha256 {
        r#"static const uint32_t SHA_K[64] = {
  0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
  0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
  0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
  0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
  0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
  0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
  0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
  0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};
static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }
static void sha256_compute(const uint8_t *msg, size_t len, uint8_t out[32]) {
  uint32_t h[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
  };
  size_t padded_len = ((len + 9 + 63) / 64) * 64;
  uint8_t *buf = (uint8_t *)calloc(padded_len, 1);
  if (!buf) exit(97);
  memcpy(buf, msg, len);
  buf[len] = 0x80;
  uint64_t bit_len = (uint64_t)len * 8;
  for (int i = 0; i < 8; i++) buf[padded_len - 1 - i] = (uint8_t)(bit_len >> (8 * i));
  for (size_t off = 0; off < padded_len; off += 64) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
      w[i] = ((uint32_t)buf[off + 4*i] << 24) | ((uint32_t)buf[off + 4*i + 1] << 16) |
             ((uint32_t)buf[off + 4*i + 2] << 8) | (uint32_t)buf[off + 4*i + 3];
    }
    for (int i = 16; i < 64; i++) {
      uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
      uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
      w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hh=h[7];
    for (int i = 0; i < 64; i++) {
      uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
      uint32_t ch = (e & f) ^ ((~e) & g);
      uint32_t t1 = hh + S1 + ch + SHA_K[i] + w[i];
      uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
      uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
      uint32_t t2 = S0 + maj;
      hh = g; g = f; f = e; e = d + t1;
      d = c; c = b; b = a; a = t1 + t2;
    }
    h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
  }
  free(buf);
  for (int i = 0; i < 8; i++) {
    out[4*i]   = (uint8_t)(h[i] >> 24);
    out[4*i+1] = (uint8_t)(h[i] >> 16);
    out[4*i+2] = (uint8_t)(h[i] >> 8);
    out[4*i+3] = (uint8_t)(h[i]);
  }
}
void ffisha256(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen < 0 || alen < 32) exit(99);
  sha256_compute(c, (size_t)clen, a);
}
"#
    } else {
        ""
    };
    let blake3_block = if with_blake3 {
        r#"static const uint32_t B3_IV[8] = {
  0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
  0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static const uint8_t B3_PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
static inline uint32_t b3_rotr(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }
static void b3_g(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
  s[a] = s[a] + s[b] + mx;
  s[d] = b3_rotr(s[d] ^ s[a], 16);
  s[c] = s[c] + s[d];
  s[b] = b3_rotr(s[b] ^ s[c], 12);
  s[a] = s[a] + s[b] + my;
  s[d] = b3_rotr(s[d] ^ s[a], 8);
  s[c] = s[c] + s[d];
  s[b] = b3_rotr(s[b] ^ s[c], 7);
}
static void b3_round(uint32_t s[16], const uint32_t m[16]) {
  b3_g(s,0,4,8,12,m[0],m[1]);   b3_g(s,1,5,9,13,m[2],m[3]);
  b3_g(s,2,6,10,14,m[4],m[5]);  b3_g(s,3,7,11,15,m[6],m[7]);
  b3_g(s,0,5,10,15,m[8],m[9]);  b3_g(s,1,6,11,12,m[10],m[11]);
  b3_g(s,2,7,8,13,m[12],m[13]); b3_g(s,3,4,9,14,m[14],m[15]);
}
static void blake3_compute(const uint8_t *msg, size_t len, uint8_t out[32]) {
  if (len > 1024) exit(98);
  uint32_t cv[8];
  memcpy(cv, B3_IV, sizeof(cv));
  size_t nblocks = (len == 0) ? 1 : (len + 63) / 64;
  for (size_t b = 0; b < nblocks; b++) {
    uint8_t blk[64];
    memset(blk, 0, 64);
    size_t start = b * 64;
    size_t blen = (len > start) ? ((len - start > 64) ? 64 : (len - start)) : 0;
    if (blen > 0) memcpy(blk, msg + start, blen);
    uint32_t m[16];
    for (int i = 0; i < 16; i++) {
      m[i] = ((uint32_t)blk[4*i]) | ((uint32_t)blk[4*i+1] << 8) |
             ((uint32_t)blk[4*i+2] << 16) | ((uint32_t)blk[4*i+3] << 24);
    }
    uint32_t flags = 0;
    if (b == 0) flags |= 1u;
    if (b + 1 == nblocks) flags |= 2u | 8u;
    uint32_t s[16] = {
      cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
      B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3], 0u, 0u, (uint32_t)blen, flags
    };
    for (int r = 0; r < 7; r++) {
      b3_round(s, m);
      if (r < 6) {
        uint32_t nm[16];
        for (int i = 0; i < 16; i++) nm[i] = m[B3_PERM[i]];
        memcpy(m, nm, sizeof(m));
      }
    }
    for (int i = 0; i < 8; i++) cv[i] = s[i] ^ s[i + 8];
  }
  for (int i = 0; i < 8; i++) {
    out[4*i]   = (uint8_t)(cv[i]);
    out[4*i+1] = (uint8_t)(cv[i] >> 8);
    out[4*i+2] = (uint8_t)(cv[i] >> 16);
    out[4*i+3] = (uint8_t)(cv[i] >> 24);
  }
}
void ffiblake3(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen < 0 || alen < 32) exit(99);
  blake3_compute(c, (size_t)clen, a);
}
"#
    } else {
        ""
    };
    let cli_args = input_cells + arg_words;
    format!(
        r#"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

{sha_block}
{blake3_block}

static uint64_t *g_heap = NULL;
void cml_clear(void) {{}}
void cml_exit(int arg) {{
  printf("result=0x%016lx", (unsigned long)g_heap[{res_cell}]);
  for (size_t i = 0; i < {cells_used}; i++) {{
    printf(" out%zu=0x%016lx", i, (unsigned long)g_heap[i]);
  }}
  printf("\n");
  fflush(stdout);
  exit(arg);
}}

int main(int argc, char **argv) {{
  if (argc != 1 + {cli_args}) {{
    fprintf(stderr, "expected {cli_args} hex u64 args, got %d\n", argc - 1);
    return 2;
  }}
  size_t heap_sz = 1024 * 1024;
  size_t stack_sz = 1024 * 1024;
  uint8_t *mem = (uint8_t *)aligned_alloc(4096, heap_sz + stack_sz);
  if (!mem) return 3;
  memset(mem, 0, heap_sz + stack_sz);
  g_heap = (uint64_t *)mem;
  for (size_t i = 0; i < {input_cells}; i++) {{
    g_heap[i] = strtoull(argv[1 + i], NULL, 16);
  }}
  for (size_t i = 0; i < {arg_words}; i++) {{
    g_heap[{cells_used} + i] = strtoull(argv[1 + {input_cells} + i], NULL, 16);
  }}
  g_heap[{res_cell}] = 0xffffffffffffffffULL;
  cml_heap = mem;
  cml_stack = mem + heap_sz;
  cml_stackend = mem + heap_sz + stack_sz;
  cml_main();
  return 0;
}}
"#
    )
}

/// Report from bit-exact dual-target verification (`Target A` CakeML ELF ↔ `Target B` general
/// Lean-emitted `CompiledZkvmProgram` hiding ZK spine).
#[derive(Clone, Debug)]
pub struct BundleDualTargetReport {
    pub name: String,
    pub target_a_result: u64,
    pub target_b_result: u64,
    pub final_mem_words: Vec<u64>,
    pub proof_bytes: Option<usize>,
    pub target_a_exec: Duration,
    pub target_b_eval: Duration,
    pub target_b_prove: Option<Duration>,
    pub target_b_verify: Option<Duration>,
}

/// Run BOTH native CakeML Target A (`bin`) AND general Target B (`prog`) on `(stmt, wit)`:
/// verifies bit-exact `result_word` AND bit-exact final RAM words `0..cells_used`, then proves +
/// verifies Target B whenever accepted (or confirms `BundleError::WitnessMismatch` whenever rejected).
pub fn verify_bundle_dual_target(
    prog: &CompiledZkvmProgram,
    bin: &GenericTargetABinary,
    stmt: &ProgramStatement,
    wit: &ProgramWitness,
    seed: [u8; 32],
) -> Result<BundleDualTargetReport, TargetAError> {
    let sp = prog.spec();
    let mut cli_words = Vec::with_capacity(sp.input_cells + sp.pub_inputs.len() + sp.sec_inputs.len());
    cli_words.extend_from_slice(&wit.init_mem);
    cli_words.extend_from_slice(&stmt.pub_inputs);
    cli_words.extend_from_slice(&wit.sec_inputs);
    let a = bin.run(&cli_words)?;

    let t_eval = Instant::now();
    let exec = prog.evaluate(stmt, wit)?;
    let target_b_eval = t_eval.elapsed();

    if a.result_word != exec.result_word {
        return Err(TargetAError::Mismatch(format!(
            "{}: result mismatch: Target A = {:#018x}, Target B = {:#018x}",
            sp.name, a.result_word, exec.result_word
        )));
    }
    let b_mem = &exec.final_mem[..sp.cells_used];
    if a.out_words != b_mem {
        return Err(TargetAError::Mismatch(format!(
            "{}: final memory mismatch across {} cells: A={:x?}, B={:x?}",
            sp.name, sp.cells_used, a.out_words, b_mem
        )));
    }

    let (proof_bytes, target_b_prove, target_b_verify) = if a.result_word == 0 {
        if prog.is_zero_knowledge() {
            let tp = Instant::now();
            let proof = prog.zk_prove(stmt, wit, seed)?;
            let prove_d = tp.elapsed();
            let tv = Instant::now();
            prog.zk_verify(stmt, &proof)?;
            let verify_d = tv.elapsed();
            (Some(proof.byte_len().0), Some(prove_d), Some(verify_d))
        } else {
            let tp = Instant::now();
            let proof = prog.prove(stmt, wit, seed)?;
            let prove_d = tp.elapsed();
            let tv = Instant::now();
            prog.verify(stmt, &proof)?;
            let verify_d = tv.elapsed();
            (Some(proof.byte_len()), Some(prove_d), Some(verify_d))
        }
    } else {
        let refused = if prog.is_zero_knowledge() {
            matches!(prog.zk_prove(stmt, wit, seed), Err(BundleError::WitnessMismatch(_)))
        } else {
            matches!(prog.prove(stmt, wit, seed), Err(BundleError::WitnessMismatch(_)))
        };
        if !refused {
            return Err(TargetAError::Mismatch(format!(
                "{}: Target A rejected (result={:#x}) but Target B did not return WitnessMismatch",
                sp.name, a.result_word
            )));
        }
        (None, None, None)
    };

    Ok(BundleDualTargetReport {
        name: sp.name.clone(),
        target_a_result: a.result_word,
        target_b_result: exec.result_word,
        final_mem_words: a.out_words,
        proof_bytes,
        target_a_exec: a.wall_time,
        target_b_eval,
        target_b_prove,
        target_b_verify,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pancake_source_and_harness_layout_match_slice_shape() {
        for k in [4usize, 8, 16] {
            let src = pancake_source(k);
            let bytes = 8 * k;
            let dig_off = 16 + bytes;
            let pub_off = dig_off + 32;
            let res_off = pub_off + 32;
            assert!(src.contains(&format!("@sha256(base + 16, {bytes}, base + {dig_off}, 32);")));
            assert!(src.contains(&format!("(len ^ {bytes})")));
            assert!(src.contains(&format!("(magic ^ {MAGIC})")));
            assert!(src.contains(&format!("lds 1 (base + {pub_off})")));
            assert!(src.contains(&format!("st (base + {res_off}), res;")));

            let c = c_harness_source(k);
            assert!(c.contains(&format!("g_heap[{}]", 10 + k)));
            assert!(c.contains(&format!("g_heap[{}]", 6 + k)));
            assert!(c.contains(&format!("g_heap[{}]", 2 + k)));
        }
    }
}

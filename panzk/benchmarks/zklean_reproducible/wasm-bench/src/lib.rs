//! Freestanding `wasm32-unknown-unknown` (`+simd128`) browser-WASM `.zolean` prover & verifier
//! benchmark module.
//!
//! Plain linear-memory C ABI (zero `wasm-bindgen`, zero JavaScript cryptography, deterministic
//! host-supplied seeds with fail-closed `getrandom` on `wasm32`).

#![deny(warnings)]

use std::sync::Mutex;

use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use dsig_slab::zk::ZkSlabOpening;
use panzk_zkvm::proof_compiler::{ProofCompiler, digest48_hex};
use panzk_zkvm::sem_vm::{SemExecution, SemOutcome, SemVmProgram, SemVmZkProof, SemHidingPolicy, SemProveOptions};
use panzk_zkvm::zolean::{ZoleanCert, ZoleanProof, ZoleanWitness, zklean_semvm_program};
use panzk_zkvm::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};

const U64_ROUNDTRIP_FORALL_SEMBOOK: &[u8] =
    include_bytes!("../../u64_roundtrip_forall_symbolic.sembook");
const CANON_MASK_WORD: u64 = 0x00FF_00FF_00FF_00FF;

#[cfg(target_arch = "wasm32")]
fn wasm_no_ambient_entropy(_: &mut [u8]) -> Result<(), getrandom::Error> {
    Err(getrandom::Error::UNSUPPORTED)
}
#[cfg(target_arch = "wasm32")]
getrandom::register_custom_getrandom!(wasm_no_ambient_entropy);

struct BenchState {
    file: LeanExportFile,
    env: HolographicExportEnv,
    last_wit: Option<ZoleanWitness>,
    /// The goal of the last compiled theorem: the hash of its type as the `.export` states it.
    last_goal: Option<BinDigest>,
    last_proof: Vec<u8>,
}

struct FutamuraState {
    prog: SemVmProgram,
    exec: SemExecution,
    last_sem_proof: Vec<u8>,
}

static STATE: Mutex<Option<BenchState>> = Mutex::new(None);
static FUT: Mutex<Option<FutamuraState>> = Mutex::new(None);
static STATS: Mutex<Vec<u8>> = Mutex::new(Vec::new());
static LAST_ERR: Mutex<Vec<u8>> = Mutex::new(Vec::new());

fn set_err(msg: impl Into<String>) -> i32 {
    *LAST_ERR.lock().expect("err lock") = msg.into().into_bytes();
    -1
}

fn set_stats(msg: String) {
    *STATS.lock().expect("stats lock") = msg.into_bytes();
}

fn tier_to_profile(tier: u32) -> Result<BinZkProfile, i32> {
    match tier {
        0 => Ok(BinZkProfile::Everyday80),
        1 => Ok(BinZkProfile::Standard128),
        _ => Err(set_err(format!("unknown tier {tier} (expected 0=Everyday80, 1=Standard128)"))),
    }
}

/// Allocate `len` bytes in WASM linear memory.
#[unsafe(no_mangle)]
pub extern "C" fn zk_alloc(len: usize) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(len.max(1));
    let ptr = v.as_mut_ptr();
    std::mem::forget(v);
    ptr
}

/// Free a buffer previously allocated by [`zk_alloc`].
///
/// # Safety
/// `ptr` must have been returned by `zk_alloc(len)` and not previously freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zk_free(ptr: *mut u8, len: usize) {
    // SAFETY: matches `zk_alloc(len)` allocation with capacity `len.max(1)`.
    drop(unsafe { Vec::from_raw_parts(ptr, 0, len.max(1)) });
}

#[unsafe(no_mangle)]
pub extern "C" fn zk_stats_ptr() -> *const u8 {
    STATS.lock().expect("stats lock").as_ptr()
}

#[unsafe(no_mangle)]
pub extern "C" fn zk_stats_len() -> usize {
    STATS.lock().expect("stats lock").len()
}

#[unsafe(no_mangle)]
pub extern "C" fn zk_err_ptr() -> *const u8 {
    LAST_ERR.lock().expect("err lock").as_ptr()
}

#[unsafe(no_mangle)]
pub extern "C" fn zk_err_len() -> usize {
    LAST_ERR.lock().expect("err lock").len()
}

/// Parse an authentic Lean 4 `.export` UTF-8 buffer and build the pinned transitive `Init`
/// `HolographicExportEnv` (`stop_before = "ZkLeanBench.one_add_one"`).
///
/// # Safety
/// `export_ptr..export_ptr + export_len` must be valid initialized UTF-8 bytes in WASM memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zk_init_export(export_ptr: *const u8, export_len: usize) -> i32 {
    // SAFETY: caller guarantees valid slice in linear memory.
    let bytes = unsafe { std::slice::from_raw_parts(export_ptr, export_len) };
    let Ok(src) = std::str::from_utf8(bytes) else {
        return set_err("export payload is not valid UTF-8");
    };
    let file = match LeanExportFile::parse(src) {
        Ok(f) => f,
        Err(e) => return set_err(format!("LeanExportFile::parse failed: {e:?}")),
    };
    let env = match HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZkLeanBench.one_add_one"))
    {
        Ok(e) => e,
        Err(e) => return set_err(format!("HolographicExportEnv failed: {e:?}")),
    };
    let prog = zklean_semvm_program();
    let json = format!(
        "{{\"decls\":{},\"env_entries\":{},\"env_root\":\"{}\",\"book_digest\":\"{}\",\"regions\":{}}}",
        file.decls.len(),
        env.holo.entries.len(),
        digest48_hex(&env.env_root()),
        digest48_hex(prog.book_digest()),
        prog.regions().len(),
    );
    set_stats(json);
    *STATE.lock().expect("state lock") = Some(BenchState {
        file,
        env,
        last_wit: None,
        last_goal: None,
        last_proof: Vec::new(),
    });
    0
}

/// Compile a theorem from the loaded `.export` into an optimized `.zolean` witness (via
/// `ZoleanDerivationCompiler` + `ProofCompiler`), ready for `zk_prove_compiled`.
///
/// # Safety
/// `name_ptr..name_ptr + name_len` must be valid initialized UTF-8 bytes in WASM memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zk_compile_theorem(name_ptr: *const u8, name_len: usize) -> i32 {
    // SAFETY: caller guarantees valid slice in linear memory.
    let bytes = unsafe { std::slice::from_raw_parts(name_ptr, name_len) };
    let Ok(name) = std::str::from_utf8(bytes) else {
        return set_err("theorem name is not valid UTF-8");
    };
    let mut guard = STATE.lock().expect("state lock");
    let Some(st) = guard.as_mut() else {
        return set_err("call zk_init_export before zk_compile_theorem");
    };
    let compiled = match ZoleanDerivationCompiler::compile_poly_theorem_with_options(
        &st.env, &st.file, name, &[], None, false,
    ) {
        Ok(c) => c,
        Err(e) => return set_err(format!("compile_theorem({name}) failed: {e:?}")),
    };
    let compiler = ProofCompiler::new();
    let (opt_wit, opt_stats) = match compiler.compile(&st.env.holo, &compiled.witness) {
        Ok(x) => x,
        Err(e) => return set_err(format!("ProofCompiler::compile({name}) failed: {e:?}")),
    };
    let (exec, goal_h) = match opt_wit.execute(&st.env.holo) {
        Ok(x) => x,
        Err(e) => return set_err(format!("execute({name}) failed: {e:?}")),
    };
    // The expected goal comes from the theorem's type in the `.export`, lowered directly, not
    // from the derivation compiler whose output is about to be proved.
    let stated = match st.env.decl_type_hash_in_file(&st.file, name) {
        Ok(h) => h,
        Err(e) => return set_err(format!("type hash of {name} failed: {e:?}")),
    };
    if goal_h != compiled.goal_expr_hash || goal_h != stated {
        return set_err("compiled goal is not the type the .export states for this theorem");
    }
    let total_acts: usize = exec.activation_counts.iter().sum();
    let json = format!(
        "{{\"theorem\":\"{}\",\"lvls\":{},\"exprs\":{},\"facts\":{},\"activations\":{},\"hash_ops\":{},\"goal_hash\":\"{}\"}}",
        name,
        opt_stats.levels_after,
        opt_stats.exprs_after,
        opt_stats.facts_after,
        total_acts,
        exec.hash_ops.len(),
        digest48_hex(&goal_h),
    );
    set_stats(json);
    let rows = opt_stats.total_rows_after() as i32;
    st.last_wit = Some(opt_wit);
    st.last_goal = Some(stated);
    rows
}

/// Prove the last compiled theorem in hiding post-quantum ZK (`ZKU1`) inside WASM
/// (`tier = 0`: `Everyday80`, `tier = 1`: `Standard128`). Returns serialized `.zolean` byte length.
#[unsafe(no_mangle)]
pub extern "C" fn zk_prove_compiled(tier: u32, seed_byte: u32) -> i32 {
    let profile = match tier_to_profile(tier) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let mut guard = STATE.lock().expect("state lock");
    let Some(st) = guard.as_mut() else {
        return set_err("call zk_init_export first");
    };
    let Some(wit) = st.last_wit.as_ref() else {
        return set_err("call zk_compile_theorem before zk_prove_compiled");
    };
    let cert = match ZoleanCert::prove_zklean_zk(&st.env.holo, wit, profile, [seed_byte as u8; 32]) {
        Ok(c) => c,
        Err(e) => return set_err(format!("prove_zklean_zk failed: {e:?}")),
    };
    let is_uniform = matches!(
        &cert.proof,
        ZoleanProof::Zk(pf) if matches!(pf.opening, ZkSlabOpening::Uniform(_))
    );
    if !is_uniform {
        return set_err("proof did not use the uniform hiding opening");
    }
    let bytes = cert.to_bytes();
    let len = bytes.len();
    st.last_proof = bytes;
    len as i32
}

/// Deserialize and verify the last proved `.zolean` certificate inside WASM against `Qrom128`, as
/// a closed theorem: the last compiled theorem's stated type, in the loaded `Init` prefix
/// environment, with no imported hypothesis.
#[unsafe(no_mangle)]
pub extern "C" fn zk_verify_last(tier: u32) -> i32 {
    let profile = match tier_to_profile(tier) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let guard = STATE.lock().expect("state lock");
    let Some(st) = guard.as_ref() else {
        return set_err("call zk_init_export first");
    };
    if st.last_proof.is_empty() {
        return set_err("no proof in buffer");
    }
    let Some(cert) = ZoleanCert::from_bytes(&st.last_proof) else {
        return set_err("ZoleanCert::from_bytes failed");
    };
    let Some(goal) = st.last_goal.as_ref() else {
        return set_err("call zk_compile_theorem before zk_verify_last");
    };
    match cert.verify_closed(&st.env.env_root(), goal, profile, BinTarget::Qrom128) {
        Ok(()) => 0,
        Err(e) => set_err(format!("ZoleanCert::verify_closed failed: {e:?}")),
    }
}

/// Deserialize and verify a serialized `.zolean` certificate supplied by the host as a closed
/// theorem: the goal `goal_ptr` (48 bytes) in the environment `env_root_ptr` (48 bytes). The host
/// must take both from its own reading of the statement (for the benchmark: `zk_init_export` and
/// `zk_compile_theorem` on the `.export`), never from the certificate.
///
/// # Safety
/// `cert_ptr..cert_ptr + cert_len` must be valid initialized bytes in WASM memory, and
/// `env_root_ptr` and `goal_ptr` must each point to 48 valid initialized bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zk_verify_zolean_bytes(
    cert_ptr: *const u8,
    cert_len: usize,
    env_root_ptr: *const u8,
    goal_ptr: *const u8,
    tier: u32,
) -> i32 {
    let profile = match tier_to_profile(tier) {
        Ok(p) => p,
        Err(c) => return c,
    };
    // SAFETY: caller guarantees the three ranges are valid in linear memory.
    let (bytes, env_root, goal) = unsafe {
        (
            std::slice::from_raw_parts(cert_ptr, cert_len),
            std::slice::from_raw_parts(env_root_ptr, 48),
            std::slice::from_raw_parts(goal_ptr, 48),
        )
    };
    let env_root: BinDigest = env_root.try_into().expect("48 bytes");
    let goal: BinDigest = goal.try_into().expect("48 bytes");
    let Some(cert) = ZoleanCert::from_bytes(bytes) else {
        return set_err("ZoleanCert::from_bytes failed on host certificate");
    };
    match cert.verify_closed(&env_root, &goal, profile, BinTarget::Qrom128) {
        Ok(()) => 0,
        Err(e) => set_err(format!("ZoleanCert::verify_closed failed: {e:?}")),
    }
}

/// Load the 75-row symbolic lane-partition book and run it on the public canonical masks.
///
/// A proof of that run shows only that the book accepts those two public words.
/// `forall x : UInt64, repack (unpack x) = x` follows from it through the Lean theorem
/// `u64ForallSymbolic_implies_u64_roundtrip`, which Lean checks natively and no proof here contains.
#[unsafe(no_mangle)]
pub extern "C" fn zk_init_u64_futamura() -> i32 {
    let prog = match SemVmProgram::from_lean_book_bytes(U64_ROUNDTRIP_FORALL_SEMBOOK) {
        Ok(p) => p,
        Err(e) => return set_err(format!("parse u64_roundtrip_forall_symbolic.sembook failed: {e:?}")),
    };
    let exec = match prog.execute(0, CANON_MASK_WORD, CANON_MASK_WORD, 10, [0; 4], Vec::new()) {
        Ok(e) if e.statement.outcome == SemOutcome::Ok && e.statement.ret0 == 1 => e,
        Ok(e) => return set_err(format!("unexpected lane-partition exec outcome {:?}", e.statement.outcome)),
        Err(e) => return set_err(format!("lane-partition exec failed: {e:?}")),
    };
    *FUT.lock().expect("fut lock") = Some(FutamuraState { prog, exec, last_sem_proof: Vec::new() });
    0
}

/// Prove the run of the 75-row lane-partition book inside WASM (`Uniform` ZK).
#[unsafe(no_mangle)]
pub extern "C" fn zk_prove_u64_futamura_semdsl(tier: u32, seed_byte: u32) -> i32 {
    let profile = match tier_to_profile(tier) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let mut guard = FUT.lock().expect("fut lock");
    let Some(fs) = guard.as_mut() else {
        return set_err("call zk_init_u64_futamura first");
    };
    let pf = match fs.prog.prove(&fs.exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [seed_byte as u8; 32])) {
        Ok(p) => p,
        Err(e) => return set_err(format!("lane-partition prove_zk failed: {e:?}")),
    };
    if !matches!(pf.opening, ZkSlabOpening::Uniform(_)) {
        return set_err("lane-partition proof not Uniform");
    }
    let bytes = pf.to_bytes();
    let len = bytes.len();
    fs.last_sem_proof = bytes;
    len as i32
}

/// Verify the last proof of the 75-row lane-partition run inside WASM.
#[unsafe(no_mangle)]
pub extern "C" fn zk_verify_u64_futamura_semdsl(tier: u32) -> i32 {
    let profile = match tier_to_profile(tier) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let guard = FUT.lock().expect("fut lock");
    let Some(fs) = guard.as_ref() else {
        return set_err("call zk_init_u64_futamura first");
    };
    let Some(pf) = SemVmZkProof::from_bytes(&fs.last_sem_proof) else {
        return set_err("SemVmZkProof::from_bytes failed");
    };
    match fs.prog.verify(&fs.exec.statement, &pf, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)) {
        Ok(()) => 0,
        Err(e) => set_err(format!("lane-partition verify_zk failed: {e:?}")),
    }
}

//! Bridge to the native Lean dynamic compiler `dsigc` (`lean/Dsigc.lean`).
//!
//! Runs a single warmed `dsigc serve` child process over length-prefixed stdio frames
//! (`u32le len` + `[cmd_tag, canonical_dcbor_payload]` -> `u32le len` + `[status, body]`)
//! and caches deterministic compilation outputs in memory.
//!
//! The compiler is needed only for a request no one has made before. Every answered exchange can
//! be exported as a pinned bundle ([`export_pins`]) and installed in another process
//! ([`install_pins`], or the bundle this crate ships, [`KERNEL_PINS_CBOR`]); a pinned request is
//! answered from the bundle, so the kernels it covers are lowered, proved and verified with no
//! compiler binary present. A bundle is trusted through its pin, as the fixture bundles of
//! [`crate::open_hypergraph::loader`] are.

use std::collections::{BTreeMap, HashMap};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, OnceLock};

use dsig_field::dcbor::Cbor;

pub const CMD_LOWER_REGION: u8 = 1;
pub const CMD_TO_OPTIC: u8 = 2;
pub const CMD_TRAINING_STEP: u8 = 3;
pub const CMD_CHAIN_LINK: u8 = 4;
pub const CMD_COMPILE_CERT: u8 = 5;
pub const CMD_COMPILE_MODEL: u8 = 6;
pub const CMD_CHECK_COEFFECTS: u8 = 7;
pub const CMD_EVAL_PAN: u8 = 8;
pub const CMD_LOAD_CATENA_PROG: u8 = 9;
pub const CMD_LOWER_CATENA_REGION: u8 = 10;
pub const CMD_LOWER_CATENA_WREGION: u8 = 11;
pub const CMD_EVAL_CATENA: u8 = 12;
pub const CMD_EVAL_WREGION: u8 = 13;
pub const CMD_LOWER_CATENA_SLAB: u8 = 14;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DsigcError {
    Spawn(String),
    Io(String),
    Protocol(String),
    Compiler(String),
}

impl core::fmt::Display for DsigcError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DsigcError::Spawn(m) => write!(f, "dsigc spawn failed: {m}"),
            DsigcError::Io(m) => write!(f, "dsigc I/O error: {m}"),
            DsigcError::Protocol(m) => write!(f, "dsigc protocol error: {m}"),
            DsigcError::Compiler(m) => write!(f, "dsigc compiler error: {m}"),
        }
    }
}

impl std::error::Error for DsigcError {}

/// Minimal RFC 8949 §4.2 canonical CBOR byte writer for building `dsigc` request payloads.
#[derive(Default, Debug, Clone)]
pub struct CborBuf(Vec<u8>);

impl CborBuf {
    pub fn new() -> Self {
        Self(Vec::new())
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }

    fn head(&mut self, maj: u8, n: u64) {
        let hi = maj << 5;
        if n < 24 {
            self.0.push(hi | n as u8);
        } else if n < 256 {
            self.0.push(hi | 24);
            self.0.push(n as u8);
        } else if n < 65536 {
            self.0.push(hi | 25);
            self.0.extend_from_slice(&(n as u16).to_be_bytes());
        } else if n < (1u64 << 32) {
            self.0.push(hi | 26);
            self.0.extend_from_slice(&(n as u32).to_be_bytes());
        } else {
            self.0.push(hi | 27);
            self.0.extend_from_slice(&n.to_be_bytes());
        }
    }

    pub fn uint(&mut self, n: u64) {
        self.head(0, n);
    }

    pub fn bytes(&mut self, bs: &[u8]) {
        self.head(2, bs.len() as u64);
        self.0.extend_from_slice(bs);
    }

    pub fn text(&mut self, s: &str) {
        let bs = s.as_bytes();
        self.head(3, bs.len() as u64);
        self.0.extend_from_slice(bs);
    }

    pub fn array_head(&mut self, len: usize) {
        self.head(4, len as u64);
    }

    pub fn map_head(&mut self, len: usize) {
        self.head(5, len as u64);
    }

    pub fn raw(&mut self, canonical_bytes: &[u8]) {
        self.0.extend_from_slice(canonical_bytes);
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

/// Locate the `dsigc` executable: `DSIGC_BIN`, the workspace Lean build artifact, or `PATH`.
pub fn resolve_dsigc_bin() -> PathBuf {
    if let Some(p) = std::env::var_os("DSIGC_BIN") {
        if !p.is_empty() {
            return PathBuf::from(p);
        }
    }
    let workspace_bin = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/.lake/build/bin/dsigc"));
    if workspace_bin.is_file() {
        return workspace_bin;
    }
    PathBuf::from("dsigc")
}

struct DsigcProcess {
    generation: u64,
    _child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

fn next_generation() -> u64 {
    use std::sync::atomic::{AtomicU64, Ordering};
    static GEN: AtomicU64 = AtomicU64::new(1);
    GEN.fetch_add(1, Ordering::Relaxed)
}

impl DsigcProcess {
    fn spawn() -> Result<Self, DsigcError> {
        let bin = resolve_dsigc_bin();
        let mut child = Command::new(&bin)
            .arg("serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| DsigcError::Spawn(format!("{}: {e}", bin.display())))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| DsigcError::Spawn("missing child stdin".into()))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| DsigcError::Spawn("missing child stdout".into()))?;
        Ok(Self {
            generation: next_generation(),
            _child: child,
            stdin: BufWriter::new(stdin),
            stdout: BufReader::new(stdout),
        })
    }

    fn exchange(&mut self, cmd_tag: u8, payload: &[u8]) -> Result<Vec<u8>, DsigcError> {
        let frame_len = u32::try_from(1usize.checked_add(payload.len()).ok_or_else(|| {
            DsigcError::Protocol("request too large".into())
        })?)
        .map_err(|_| DsigcError::Protocol("request exceeds u32 length".into()))?;
        self.stdin
            .write_all(&frame_len.to_le_bytes())
            .and_then(|_| self.stdin.write_all(&[cmd_tag]))
            .and_then(|_| self.stdin.write_all(payload))
            .and_then(|_| self.stdin.flush())
            .map_err(|e| DsigcError::Io(e.to_string()))?;

        let mut hdr = [0u8; 4];
        self.stdout
            .read_exact(&mut hdr)
            .map_err(|e| DsigcError::Io(e.to_string()))?;
        let resp_len = u32::from_le_bytes(hdr) as usize;
        if resp_len == 0 {
            return Err(DsigcError::Protocol("empty response frame".into()));
        }
        let mut body = vec![0u8; resp_len];
        self.stdout
            .read_exact(&mut body)
            .map_err(|e| DsigcError::Io(e.to_string()))?;
        match body[0] {
            0 => Ok(body[1..].to_vec()),
            1 => Err(DsigcError::Compiler(
                String::from_utf8_lossy(&body[1..]).into_owned(),
            )),
            other => Err(DsigcError::Protocol(format!("unknown status byte {other}"))),
        }
    }
}

fn proc_slot() -> &'static Mutex<Option<DsigcProcess>> {
    static PROC: OnceLock<Mutex<Option<DsigcProcess>>> = OnceLock::new();
    PROC.get_or_init(|| Mutex::new(None))
}

fn cache_slot() -> &'static Mutex<HashMap<(u8, Vec<u8>), Vec<u8>>> {
    static CACHE: OnceLock<Mutex<HashMap<(u8, Vec<u8>), Vec<u8>>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

/// Execute one command against the persistent `dsigc serve` worker without consulting the cache,
/// returning `(response_bytes, worker_generation)`.
pub fn call_uncached_with_gen(cmd_tag: u8, payload: &[u8]) -> Result<(Vec<u8>, u64), DsigcError> {
    let mut guard = proc_slot()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    for attempt in 0..2 {
        if guard.is_none() {
            *guard = Some(DsigcProcess::spawn()?);
        }
        let proc = guard.as_mut().unwrap();
        let generation = proc.generation;
        let res = proc.exchange(cmd_tag, payload);
        match res {
            Ok(bytes) => return Ok((bytes, generation)),
            Err(e @ DsigcError::Compiler(_)) => return Err(e),
            Err(e) => {
                *guard = None;
                if attempt == 1 {
                    return Err(e);
                }
            }
        }
    }
    unreachable!()
}

/// Current generation ID of the active `dsigc serve` worker (`0` if not yet spawned).
pub fn current_generation() -> u64 {
    proc_slot()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .map_or(0, |p| p.generation)
}

/// Execute one command against the persistent `dsigc serve` worker without consulting the cache.
pub fn call_uncached(cmd_tag: u8, payload: &[u8]) -> Result<Vec<u8>, DsigcError> {
    call_uncached_with_gen(cmd_tag, payload).map(|(b, _)| b)
}

/// The pinned compiler responses shipped with this crate (`[[name, cmd, payload, response], ..]`,
/// canonical dCBOR, written by [`export_pins`]): every `dsigc` exchange the pinned kernels need,
/// so proving and verifying them starts no compiler process.
pub const KERNEL_PINS_CBOR: &[u8] = include_bytes!("../descriptors/kernel_pins.dsig.cbor");
/// `TurboSHAKE256(KERNEL_PINS_CBOR, 0x21, 32)`.
pub const KERNEL_PINS_PIN: &str = "58121419d646dd52f2abdf6e57fc9dc5ac0c96808899de30cd4271ffe64b05e5";

/// Names of pinned exchanges: `name -> (cmd, payload)`.
fn name_slot() -> &'static Mutex<BTreeMap<String, (u8, Vec<u8>)>> {
    static NAMES: OnceLock<Mutex<BTreeMap<String, (u8, Vec<u8>)>>> = OnceLock::new();
    NAMES.get_or_init(|| Mutex::new(BTreeMap::new()))
}

static SKIP_BUILTIN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Leave [`KERNEL_PINS_CBOR`] out of this process, so that every exchange runs the compiler. The
/// bundle is keyed by the request, not by the compiler: whoever writes it, or checks that it is
/// current, calls this before any other function of this module.
pub fn ignore_shipped_pins() {
    SKIP_BUILTIN.store(true, std::sync::atomic::Ordering::SeqCst);
}

fn builtin_pins() {
    static ONCE: OnceLock<()> = OnceLock::new();
    ONCE.get_or_init(|| {
        if SKIP_BUILTIN.load(std::sync::atomic::Ordering::SeqCst) {
            return;
        }
        install_pin_entries(KERNEL_PINS_CBOR, KERNEL_PINS_PIN).expect("the pinned kernel bundle loads");
    });
}

fn install_pin_entries(bytes: &[u8], pin_hex: &str) -> Result<usize, DsigcError> {
    let bad = || DsigcError::Protocol("pin bundle: not a pinned canonical `[[name, cmd, payload, response], ..]`".into());
    let item = crate::open_hypergraph::loader::pinned_cbor(bytes, pin_hex).map_err(|_| bad())?;
    let Cbor::Array(entries) = item else { return Err(bad()) };
    let mut cache = cache_slot().lock().unwrap_or_else(|e| e.into_inner());
    let mut names = name_slot().lock().unwrap_or_else(|e| e.into_inner());
    for entry in &entries {
        let Cbor::Array(fields) = entry else { return Err(bad()) };
        let [Cbor::Text(name), Cbor::Uint(cmd), Cbor::Bytes(payload), Cbor::Bytes(response)] = fields.as_slice() else {
            return Err(bad());
        };
        let cmd = u8::try_from(*cmd).map_err(|_| bad())?;
        if !name.is_empty() {
            let name = String::from_utf8(name.clone()).map_err(|_| bad())?;
            names.insert(name, (cmd, payload.clone()));
        }
        cache.insert((cmd, payload.clone()), response.clone());
    }
    Ok(entries.len())
}

/// Install a bundle of pinned compiler responses (the format of [`export_pins`]) after checking
/// it against `pin_hex` (`TurboSHAKE256(bytes, 0x21, 32)`). Every later [`call`] or [`call_keyed`]
/// with a pinned request is answered from the bundle. Returns the number of exchanges installed.
pub fn install_pins(bytes: &[u8], pin_hex: &str) -> Result<usize, DsigcError> {
    builtin_pins();
    install_pin_entries(bytes, pin_hex)
}

/// Every exchange answered so far (pinned or compiled in this process) as a pin bundle, with its
/// pin: canonical dCBOR `[[name, cmd, payload, response], ..]` in `(cmd, payload)` order.
pub fn export_pins() -> (Vec<u8>, String) {
    builtin_pins();
    let cache = cache_slot().lock().unwrap_or_else(|e| e.into_inner());
    let names = name_slot().lock().unwrap_or_else(|e| e.into_inner());
    let mut name_of: BTreeMap<&(u8, Vec<u8>), &str> = BTreeMap::new();
    for (name, key) in names.iter() {
        name_of.insert(key, name);
    }
    let mut keys: Vec<&(u8, Vec<u8>)> = cache.keys().collect();
    keys.sort();
    let entries = keys
        .into_iter()
        .map(|key| {
            Cbor::Array(vec![
                Cbor::Text(name_of.get(key).copied().unwrap_or("").as_bytes().to_vec()),
                Cbor::Uint(u64::from(key.0)),
                Cbor::Bytes(key.1.clone()),
                Cbor::Bytes(cache[key].clone()),
            ])
        })
        .collect();
    let bytes = dsig_field::dcbor::encode_to_vec(&Cbor::Array(entries));
    let mut pin = [0u8; 32];
    dsig_field::keccak::turboshake256(&bytes, 0x21, &mut pin);
    (bytes, pin.iter().map(|b| format!("{b:02x}")).collect())
}

/// Give the answered exchange `(cmd_tag, payload)` a name, so [`pinned_by_name`] finds it in a
/// later process that installed the exported bundle. `false` when it has not been answered.
pub fn name_pin(name: &str, cmd_tag: u8, payload: &[u8]) -> bool {
    builtin_pins();
    let key = (cmd_tag, payload.to_vec());
    if !cache_slot().lock().unwrap_or_else(|e| e.into_inner()).contains_key(&key) {
        return false;
    }
    name_slot().lock().unwrap_or_else(|e| e.into_inner()).insert(name.to_owned(), key);
    true
}

/// The pinned exchange called `name`: `(cmd_tag, payload, response)`.
pub fn pinned_by_name(name: &str) -> Option<(u8, Vec<u8>, Vec<u8>)> {
    builtin_pins();
    let (cmd, payload) = name_slot().lock().unwrap_or_else(|e| e.into_inner()).get(name)?.clone();
    let response = cache_slot().lock().unwrap_or_else(|e| e.into_inner()).get(&(cmd, payload.clone()))?.clone();
    Some((cmd, payload, response))
}

fn cached(key: &(u8, Vec<u8>)) -> Option<Vec<u8>> {
    builtin_pins();
    cache_slot().lock().unwrap_or_else(|e| e.into_inner()).get(key).cloned()
}

/// Execute one deterministic `dsigc` command. A request that is pinned ([`KERNEL_PINS_CBOR`],
/// [`install_pins`]) or was already answered in this process is answered from memory; only an
/// unseen request starts the compiler.
pub fn call(cmd_tag: u8, payload: &[u8]) -> Result<Vec<u8>, DsigcError> {
    call_keyed(cmd_tag, payload, || call_uncached(cmd_tag, payload))
}

/// [`call`] for an exchange whose wire request is not its own key (a request that names a
/// per-process handle): `key` stands for the request in the pin bundle, and `compile` runs the
/// exchange when `key` is neither pinned nor answered yet.
pub fn call_keyed(
    cmd_tag: u8,
    key: &[u8],
    compile: impl FnOnce() -> Result<Vec<u8>, DsigcError>,
) -> Result<Vec<u8>, DsigcError> {
    let key = (cmd_tag, key.to_vec());
    if let Some(hit) = cached(&key) {
        return Ok(hit);
    }
    let out = compile()?;
    cache_slot()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(key, out.clone());
    Ok(out)
}

/// Dynamically compile a certificate specification (`nfa`, `datalog`, `farkas`, `stratified`,
/// `policy`, `linear`, `parity`, `ctl`, `ctl-nu`, `cfg`, `egraph`) via `dsigc compile-cert`.
/// Returns `(descriptor_dcbor_bytes, manifest_text, pin_hex)`.
pub fn compile_cert(kind: &str, spec: &str) -> Result<(Vec<u8>, String, String), DsigcError> {
    let mut buf = CborBuf::with_capacity(kind.len() + spec.len() + 16);
    buf.array_head(2);
    buf.text(kind);
    buf.text(spec);
    let resp = call(CMD_COMPILE_CERT, &buf.into_bytes())?;
    decode_cert_response(&resp).ok_or_else(|| DsigcError::Protocol("malformed compile-cert response".into()))
}

fn read_cbor_head(bs: &[u8], pos: &mut usize) -> Option<(u8, u64)> {
    let b = *bs.get(*pos)?;
    *pos += 1;
    let maj = b >> 5;
    let ai = b & 31;
    let n = if ai < 24 {
        ai as u64
    } else if ai == 24 {
        let v = *bs.get(*pos)? as u64;
        *pos += 1;
        v
    } else if ai == 25 {
        let slice: [u8; 2] = bs.get(*pos..*pos + 2)?.try_into().ok()?;
        *pos += 2;
        u16::from_be_bytes(slice) as u64
    } else if ai == 26 {
        let slice: [u8; 4] = bs.get(*pos..*pos + 4)?.try_into().ok()?;
        *pos += 4;
        u32::from_be_bytes(slice) as u64
    } else if ai == 27 {
        let slice: [u8; 8] = bs.get(*pos..*pos + 8)?.try_into().ok()?;
        *pos += 8;
        u64::from_be_bytes(slice)
    } else {
        return None;
    };
    Some((maj, n))
}

fn decode_cert_response(bs: &[u8]) -> Option<(Vec<u8>, String, String)> {
    let mut pos = 0;
    let (maj, len) = read_cbor_head(bs, &mut pos)?;
    if maj != 4 || len != 3 {
        return None;
    }
    let (m0, l0) = read_cbor_head(bs, &mut pos)?;
    if m0 != 2 {
        return None;
    }
    let l0 = usize::try_from(l0).ok()?;
    let desc = bs.get(pos..pos + l0)?.to_vec();
    pos += l0;

    let (m1, l1) = read_cbor_head(bs, &mut pos)?;
    if m1 != 3 {
        return None;
    }
    let l1 = usize::try_from(l1).ok()?;
    let manifest = String::from_utf8(bs.get(pos..pos + l1)?.to_vec()).ok()?;
    pos += l1;

    let (m2, l2) = read_cbor_head(bs, &mut pos)?;
    if m2 != 3 {
        return None;
    }
    let l2 = usize::try_from(l2).ok()?;
    let pin = String::from_utf8(bs.get(pos..pos + l2)?.to_vec()).ok()?;
    pos += l2;
    if pos != bs.len() {
        return None;
    }
    Some((desc, manifest, pin))
}

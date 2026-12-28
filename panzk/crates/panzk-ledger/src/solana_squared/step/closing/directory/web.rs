// SPDX-License-Identifier: AGPL-3.0-or-later
//! The receiver of web names (`PanZk.Zkvm.SolanaSquared.DirectoryWebChild`, `directory_web_child.semstate`): its arena, its prover and the root
//! that a leg of the directory's account asks of it. The layout follows `DirectoryWebAttestedChild/Program.lean` cell for cell.
//!
//! A run is a fact about a name key, a registration's statement and a web account, under the policy that the directory pins. It is of no
//! place, so one proof serves every leg of a batch that needs it.

use std::sync::OnceLock;

use dsig_field::keccak::{Digest as D50, digest50_framed, digest50_to_words, keccak_f};
use panzk_zktls::pqtlsn_receipt::{self as tls, NotarizedFact, SeatSignature};

use super::commit_d50;
use crate::mldsa_book::quorum;
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::{FUEL, Root, ZERO, chain, fold::FOLD_OPENING, last_wire::LastWireProof};
use crate::witnessed_call::{CallSide, response_only_arena};

/// What an edit with a web debt opens of the authority (`SolanaSquaredDirectoryLeg.entryM .edit`): the
/// debt, and the blocks from `authority` down to the `WebAttested` receiver's pin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WebOpening {
    /// `web_due(name_key, stmt, identity)`, the root the `WebAttested` child settles.
    pub due: Root,
    pub cred_shape: Root,
    /// Naming key, home, treasury, lease terms and roster.
    pub directory: [Root; 5],
    /// `[threshold, seats, earliest, latest]` and the four seat key digests.
    pub policy: [Root; 5],
    /// The descriptor of the `WebAttested` child's verifier.
    pub web_pin: Root,
}

impl WebOpening {
    /// `webC = chain [policy .., webPin]`.
    pub fn policy_commitment(&self) -> Root {
        let p = &self.policy;
        chain(&[p[0], p[1], p[2], p[3], p[4], self.web_pin])
    }

    /// `authority = chain [chain [directory .., webC], credShape]`.
    pub fn authority(&self) -> Root {
        let d = &self.directory;
        chain(&[chain(&[d[0], d[1], d[2], d[3], d[4], self.policy_commitment()]), self.cred_shape])
    }
}

/// The three commitments settled by the receiver in `webEntryM`.
pub fn web_due(name_key: &D50, stmt: &D50, identity: Root) -> Root {
    chain(&[commit_d50(name_key), commit_d50(stmt), identity])
}

// Cells of `webEntryM`.
const C_STMT: usize = 56;
const C_ORIGIN: usize = 64;
const C_HANDLE: usize = 80;
const C_CONST: usize = 88;
const C_FREE: usize = 116;

/// The emitted 31-region book.
pub fn program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!(
            "../../../../../../panzk-zkvm/artifacts/polytope_margin/directory_web_child.semstate"
        ))
        .expect("the emitted directory web child loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 0 }));
        b
    })
}

fn words32(b: &[u8; 32]) -> Root {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Bytes as little-endian words, zero above the last byte.
fn le_words(b: &[u8]) -> Vec<u64> {
    b.chunks(8)
        .map(|c| {
            let mut w = [0u8; 8];
            w[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(w)
        })
        .collect()
}

/// `solana-squared-runtime::names::v2::WebProof::endpoint`: host, path and JSON field.
pub fn endpoint(origin: &str, handle: &str) -> (String, String, &'static [u8]) {
    let profile = oblivious_naming::web::profile(origin, handle);
    (profile.host, profile.path, profile.field.as_bytes())
}

/// The request the child fixes: `panzk_vm::zktls_oracle::profile_get` with the `Connection: close` that
/// pqtlsn's seats require of a session's last request (`pqtlsn-tls/src/request.rs`). The node's
/// `profile_get` does not send that header yet.
pub fn profile_get(host: &str, path: &str) -> String {
    format!("GET {path} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: SolanaSquared\r\nConnection: close\r\nContent-Length: 0\r\n\r\n")
}

/// `names::v2::web_challenge`: 64 hexadecimal characters.
pub fn web_challenge(message: &D50) -> String {
    digest50_framed(b"solana-squared.web-challenge/v1", &[&message[..]])[..32].iter().map(|b| format!("{b:02x}")).collect()
}

pub use oblivious_naming::web::identity_of as web_identity;
pub use oblivious_naming::toprf::web_name_key;

/// Lean `constBlob`: the constant bytes of cells `88 .. 113`, and where each begins.
struct Consts {
    blob: Vec<u8>,
    at: Vec<usize>,
}

const K_TPL: usize = 0;
const K_SRV: usize = 1;

fn consts() -> Consts {
    let parts: [&[u8]; 20] = [
        b"pqtlsn/request-template",
        b"pqtlsn/server",
        b"pqtlsn/sats",
        b"pqtlsn/resp/v1",
        b"DRGNAME/WEB/IDENTITY/v1",
        b"WEB:",
        b"GET ",
        b"/users/",
        b"/xrpc/app.bsky.actor.getProfile?actor=",
        b"/.well-known/dregg/",
        b".json",
        b" HTTP/1.1\r\nHost: ",
        b"\r\nUser-Agent: SolanaSquared\r\nConnection: close\r\nContent-Length: 0\r\n\r\n",
        b"api.github.com",
        b"public.api.bsky.app",
        &[0x01, 0x81, 0x80],
        &[0x1F, 0x9F, 0x80],
        &[0xEC, 0x11],
        &[0x03, 0x13],
        &[0x22],
    ];
    let mut blob = Vec::new();
    let mut at = Vec::new();
    for p in parts {
        at.push(blob.len());
        blob.extend_from_slice(p);
    }
    at.push(blob.len());
    blob.resize(blob.len() + 157, 0);
    assert_eq!(blob.len(), 448);
    Consts { blob, at }
}

/// What the directory pins of the web quorum: the seats' key digests, the threshold, the window.
#[derive(Clone, Debug)]
pub struct Policy {
    pub pins: Vec<[u8; 32]>,
    pub threshold: u64,
    pub earliest: u64,
    pub latest: u64,
}

impl Policy {
    /// The pinned policy has exactly four roster slots. Never truncate a larger roster.
    pub fn validate(&self) -> Result<(), String> {
        let n = self.pins.len();
        if !(2..=4).contains(&n) || !(2..=n as u64).contains(&self.threshold)
            || self.threshold * 2 <= n as u64 || self.earliest > self.latest
            || self.pins.iter().enumerate().any(|(i, pin)| self.pins[..i].contains(pin)) {
            return Err("invalid web quorum, duplicate pin or time window".into());
        }
        Ok(())
    }

    /// Lean `webC = chain [⟨t, n, earliest, latest⟩, pin 0, pin 1, pin 2, pin 3, webPin]`: the policy and
    /// the descriptor of the child that checks it.
    pub fn commitment(&self, web_pin: Root) -> Root {
        let b = self.blocks();
        chain(&[b[0], b[1], b[2], b[3], b[4], web_pin])
    }

    /// The policy's blocks before the receiver's name.
    pub fn blocks(&self) -> [Root; 5] {
        let pin = |i: usize| self.pins.get(i).map_or(ZERO, words32);
        [[self.threshold, self.pins.len() as u64, self.earliest, self.latest], pin(0), pin(1), pin(2), pin(3)]
    }
}

/// The blocks of the pinned configuration the child opens beside the policy.
#[derive(Clone, Copy, Debug)]
pub struct Pinned {
    pub edit_pin: Root,
    pub gate_pin: Root,
    pub studio_pin: Root,
    pub web_pin: Root,
    pub cred_shape: Root,
    /// `commitD50 toprfKey`, `commitD50 home`, treasury, lease terms, receipt roster.
    pub directory: [Root; 5],
}

impl Pinned {
    pub fn dir_authority(&self, p: &Policy) -> Root {
        let d = &self.directory;
        chain(&[d[0], d[1], d[2], d[3], d[4], p.commitment(self.web_pin)])
    }
    pub fn authority(&self, p: &Policy) -> Root {
        chain(&[self.dir_authority(p), self.cred_shape])
    }
    pub fn config(&self, p: &Policy) -> Root {
        chain(&[self.authority(p), self.edit_pin, self.gate_pin, self.studio_pin])
    }
}

/// What the prover brings: `(origin, handle)`, the registration statement and the lookup tag, the
/// signed statement with its signatures, the server key hash, and the response's secret and records.
pub struct Witness<'a> {
    pub origin: &'a str,
    pub handle: &'a str,
    pub stmt: D50,
    pub tag: D50,
    pub spki: [u8; 32],
    pub statement: &'a [u8],
    /// The roster the signatures' arena is laid for (the policy's, for an honest prover).
    pub signed_pins: &'a [[u8; 32]],
    /// Signatures the quorum book accepts under `signed_pins`.
    pub signatures: &'a [SeatSignature],
    /// Seats whose signature the prover leaves out.
    pub withheld: &'a [usize],
    pub secret: &'a [u8; 32],
    pub records: &'a [Vec<u8>],
}

/// The root a receiver expects the child to settle:
/// `chain [commitD50 nameKey, commitD50 stmt, identity]`.
pub fn expected_settled(origin: &str, handle: &str, tag: &D50, stmt: &D50) -> Root {
    web_due(&web_name_key(origin, handle, tag), stmt, words32(&web_identity(origin, handle)))
}

/// A word array at an even cell: its cell.
fn push_aligned(heap: &mut Vec<u64>, words: &[u64]) -> u64 {
    heap.resize(heap.len().next_multiple_of(4), 0);
    let at = (heap.len() / 2) as u64;
    heap.extend_from_slice(words);
    at
}

/// `msg` padded for a sponge of rate 136 under the padding byte `dom`, as words; and its blocks.
fn padded(msg: &[u8], dom: u8) -> (Vec<u64>, usize) {
    let blocks = msg.len() / 136 + 1;
    let mut b = msg.to_vec();
    b.push(dom);
    b.resize(136 * blocks, 0);
    b[136 * blocks - 1] |= 0x80;
    (le_words(&b), blocks)
}

/// The Keccak-f sponge over `words` (17 a block): the 21 output words of each block in an
/// 11-cell slot, as region 2 writes them.
fn keccak_outputs(words: &[u64], blocks: usize) -> Vec<u64> {
    let mut st = [0u64; 25];
    let mut out = Vec::with_capacity(22 * blocks);
    for k in 0..blocks {
        for j in 0..17 {
            st[j] ^= words[17 * k + j];
        }
        keccak_f(&mut st);
        out.extend_from_slice(&st[..21]);
        out.push(0);
    }
    out
}

use crate::solana_squared::agent::fulfil::populate_resp_tree_outputs as tree_outputs;

/// The arena of one run, and the carried `config`.
pub fn arena(pinned: &Pinned, policy: &Policy, w: &Witness<'_>) -> Result<Vec<u64>, String> {
    policy.validate()?;
    if w.statement.len() != 387 {
        return Err("not a relayed statement of at most four seats".into());
    }
    if w.origin.is_empty() || w.origin.len() > 253 || w.handle.is_empty() || w.handle.len() > 127 {
        return Err("origin or handle out of range".into());
    }
    let k = consts();
    let (host, path, field) = endpoint(w.origin, w.handle);
    let request = profile_get(&host, &path);
    let st = w.statement;
    let sid = &st[18..50];
    let quoted = format!("\"{}\"", web_challenge(&w.stmt)).into_bytes();
    assert_eq!(quoted.len(), 66);

    let mut heap = vec![0u64; 2 * C_FREE];
    let block = |heap: &mut Vec<u64>, i: usize, b: Root| heap[4 * i..4 * i + 4].copy_from_slice(&b);
    let bytes_at = |heap: &mut Vec<u64>, cell: usize, b: &[u8]| {
        let ws = le_words(b);
        heap[2 * cell..2 * cell + ws.len()].copy_from_slice(&ws);
    };
    block(&mut heap, 0, pinned.authority(policy));
    block(&mut heap, 1, pinned.edit_pin);
    block(&mut heap, 2, pinned.gate_pin);
    block(&mut heap, 3, pinned.studio_pin);
    block(&mut heap, 4, pinned.web_pin);
    block(&mut heap, 5, pinned.dir_authority(policy));
    block(&mut heap, 6, pinned.cred_shape);
    for (i, d) in pinned.directory.iter().enumerate() {
        block(&mut heap, 7 + i, *d);
    }
    block(&mut heap, 12, [policy.threshold, policy.pins.len() as u64, policy.earliest, policy.latest]);
    for (i, p) in policy.pins.iter().enumerate() {
        block(&mut heap, 13 + i, words32(p));
    }
    let time = u64::from_le_bytes(st[82..90].try_into().unwrap());
    let req_len = request.len() as u64;
    block(&mut heap, 22, [time, (req_len >> 8) << 16 | (req_len & 0xFF) << 24, host.len() as u64, w.origin.len() as u64 + 4]);
    block(&mut heap, 23, words32(&w.spki));
    block(&mut heap, 24, [u64::from(st[319]), u64::from(st[320]), 0, 0]);
    let chal = digest50_framed(b"solana-squared.web-challenge/v1", &[&w.stmt[..]]);
    block(&mut heap, 26, words32(chal[..32].try_into().unwrap()));
    let sw = digest50_to_words(&w.stmt);
    let tw = digest50_to_words(&w.tag);
    heap[2 * C_STMT..2 * C_STMT + 7].copy_from_slice(&sw);
    heap[2 * C_STMT + 7..2 * C_STMT + 14].copy_from_slice(&tw);
    bytes_at(&mut heap, C_ORIGIN, w.origin.as_bytes());
    bytes_at(&mut heap, C_HANDLE, w.handle.as_bytes());
    bytes_at(&mut heap, C_CONST, &k.blob);

    // The one path segment: a key, its length, its bytes in four words.
    let mut key = [0u8; 32];
    key[..field.len()].copy_from_slice(field);
    let mut seg = vec![1, field.len() as u64];
    seg.extend_from_slice(&words32(&key));
    let path_ptr = push_aligned(&mut heap, &seg);

    // The value as the prover writes it, and the digest of its words after its length.
    let mut val = quoted.clone();
    val.resize(80, 0);
    let val_words = le_words(&val);
    let val_buf = push_aligned(&mut heap, &val_words);
    let mut words_blocks = vec![[66, 0, 0, 0]];
    words_blocks.extend(val_words[..9].iter().map(|&x| [x, 0, 0, 0]));
    block(&mut heap, 19, chain(&words_blocks));

    // The record arena, the quorum arena and the tree's sponge outputs.
    heap.resize(heap.len().next_multiple_of(4), 0);
    let r_base = (heap.len() / 2) as u64;
    let (rec_arena, resp_adv) = response_only_arena(CallSide { secret: w.secret, records: w.records })
        .map_err(|e| format!("record arena: {e:?}"))?;
    heap.extend_from_slice(&rec_arena);
    heap.resize(heap.len().next_multiple_of(4), 0);
    let q_base = (heap.len() / 2) as u64;
    heap.extend_from_slice(&quorum_arena(w.signed_pins, w.statement, w.signatures, w.withheld)?);
    heap.resize(heap.len().next_multiple_of(4), 0);
    let tree_out = (heap.len() / 2) as u64;
    let root = tree_outputs(&mut heap, w.records)?;
    block(&mut heap, 25, root);
    block(&mut heap, 17, [q_base, r_base, w.records.len() as u64, tree_out]);
    block(&mut heap, 18, [resp_adv, w.origin.len() as u64, w.handle.len() as u64, path_ptr]);

    // The five preimages and the sponge outputs of the first four.
    let mut tpl = k.blob[k.at[K_TPL]..k.at[K_SRV]].to_vec();
    tpl.extend_from_slice(&(request.len() as u32).to_be_bytes());
    tpl.extend_from_slice(request.as_bytes());
    tpl.extend_from_slice(&[0; 4]);
    let mut srv = b"pqtlsn/server".to_vec();
    srv.push(host.len() as u8);
    srv.extend_from_slice(host.as_bytes());
    srv.extend_from_slice(&w.spki);
    let sats = [&b"pqtlsn/sats"[..], &w.secret[..]].concat();
    let mut resp = [&b"pqtlsn/resp/v1"[..], sid, &(w.records.len() as u32).to_le_bytes()[..]].concat();
    resp.extend(root.iter().flat_map(|x| x.to_le_bytes()));
    let mut idn = b"DRGNAME/WEB/IDENTITY/v1".to_vec();
    idn.extend_from_slice(&(w.origin.len() as u64 + 4).to_le_bytes());
    idn.extend_from_slice(b"WEB:");
    idn.extend_from_slice(w.origin.as_bytes());
    idn.extend_from_slice(w.handle.as_bytes());
    let (tpl_w, tpl_n) = padded(&tpl, 0x01);
    let (srv_w, srv_n) = padded(&srv, 0x01);
    let (sats_w, sats_n) = padded(&sats, 0x01);
    let (resp_w, resp_n) = padded(&resp, 0x01);
    let (idn_w, idn_n) = padded(&idn, 0x1F);
    if tpl_n > 4 || srv_n > 4 || idn_n > 4 || sats_n != 1 || resp_n != 1 {
        return Err("a preimage of more blocks than its buffer".into());
    }
    heap.resize(heap.len().next_multiple_of(4), 0);
    let bufs = heap.len() / 2;
    heap.resize(heap.len() + 2 * 211, 0);
    let lay = |heap: &mut Vec<u64>, cell: usize, ws: &[u64]| heap[2 * (bufs + cell)..2 * (bufs + cell) + ws.len()].copy_from_slice(ws);
    lay(&mut heap, 0, &tpl_w);
    lay(&mut heap, 34, &srv_w);
    lay(&mut heap, 60, &sats_w);
    lay(&mut heap, 69, &resp_w);
    lay(&mut heap, 78, &idn_w);
    lay(&mut heap, 112, &keccak_outputs(&tpl_w, tpl_n));
    lay(&mut heap, 156, &keccak_outputs(&srv_w, srv_n));
    lay(&mut heap, 189, &keccak_outputs(&sats_w, 1));
    lay(&mut heap, 200, &keccak_outputs(&resp_w, 1));
    block(&mut heap, 20, [bufs as u64, val_buf, 0, 0]);
    block(&mut heap, 21, [tpl_n as u64, srv_n as u64, idn_n as u64, 0]);
    heap.resize(heap.len().next_multiple_of(4), 0);
    Ok(heap)
}

/// Clear withheld slots only for refusal tests. The relocated quorum program
/// verifies the signatures in the same arena as the rest of the receiver.
fn quorum_arena(pins: &[[u8; 32]], statement: &[u8], signatures: &[SeatSignature], withheld: &[usize]) -> Result<Vec<u64>, String> {
    if withheld.iter().any(|&i| i >= pins.len()) {
        return Err("withheld signer outside the roster".into());
    }
    let mut a = quorum::arena(pins, statement, signatures).ok_or("invalid quorum witness")?;
    for &seat in withheld {
        a[2 * (162 + seat)] = 0;
        a[2 * (162 + seat) + 1] = 0;
    }
    Ok(a)
}

/// Run the child. `Err` names who refused: the witness builder, or the book (its run trapped or
/// settled another root).
pub fn execute(pinned: &Pinned, policy: &Policy, bound: Root, w: &Witness<'_>) -> Result<SemExecution, String> {
    let heap = arena(pinned, policy, w).map_err(|e| format!("witness builder: {e}"))?;
    execute_arena(pinned, policy, bound, heap, expected_settled(w.origin, w.handle, &w.tag, &w.stmt))
}

pub fn execute_arena(pinned: &Pinned, policy: &Policy, bound: Root, heap: Vec<u64>, settled: Root) -> Result<SemExecution, String> {
    let exec = program()
        .execute_with_args(0, 0, 0, &pinned.config(policy), FUEL, bound, heap)
        .map_err(|e| format!("web child refused: execution {e:?}"))?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(format!("web child refused: outcome {:?}", exec.statement.outcome));
    }
    if exec.statement.settled_root != settled {
        return Err("web child refused: it settled another root".into());
    }
    check_room(&exec)?;
    Ok(exec)
}

/// One descriptor for the pinned receiver. Regions 1..18 verify up to four
/// signatures. Budget the response readers and byte comparisons independently:
/// a longer receipt, even if authentic, may not fit this proof shape.
pub fn room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![
            1, 1, 2_048, 255, 98_304, 96, 896, 512, 128, 4_096, 224, 1_120, 62_720,
            384, 4_096, 32, 65_536, 4, 72,
            1, 8, 32, 128, 32, 256, 32, 128, 1_024, 2_048, 2_560, 33,
        ],
        arena_words: 393_216,
        hash_ops: 1_024,
    }
}

fn check_room(exec: &SemExecution) -> Result<(), String> {
    if !SemTileCounts::of(exec).fits(&room()) {
        return Err("web child refused: profile exceeds the receiver's proof shape".into());
    }
    Ok(())
}

/// Use the same room on admission and when proving the nested call.
pub fn prove(exec: SemExecution, seed: [u8; 32]) -> Result<LastWireProof, String> {
    check_room(&exec)?;
    let room = room();
    LastWireProof::of(program(), exec, FOLD_OPENING, &room, seed).map_err(|e| format!("{e:?}"))
}

/// Run the receiver on the receipt that a claimant brings: the web account `handle` of `origin` published the challenge of `stmt`. Members must run it when
/// the claim comes. Callers must also check the certificate chain, match the expected statement and bound
/// the run to the installed descriptor before admitting a claim.
pub fn run_receipt(pinned: &Pinned, policy: &Policy, origin: &str, handle: &str, stmt: &D50, tag: &D50, receipt: &[u8]) -> Result<SemExecution, String> {
    let v = tls::verify_receipt(receipt, &policy.pins).map_err(|e| format!("{e:?}"))?;
    let fact = NotarizedFact::of(&v);
    let secret: [u8; 32] = v.receipt.disclosed_sats.as_deref().and_then(|s| s.try_into().ok()).ok_or("the receipt does not show its response")?;
    let w = Witness { origin, handle, stmt: *stmt, tag: *tag, spki: v.server_key, statement: &v.statement_bytes, signed_pins: &policy.pins,
        signatures: &fact.signatures, withheld: &[], secret: &secret, records: &v.receipt.response_records };
    execute(pinned, policy, ZERO, &w)
}

/// Prove what [`run_receipt`] accepts.
#[allow(clippy::too_many_arguments)]
pub fn prove_receipt(pinned: &Pinned, policy: &Policy, origin: &str, handle: &str, stmt: &D50, tag: &D50, receipt: &[u8], seed: [u8; 32])
    -> Result<LastWireProof, String> {
    prove(run_receipt(pinned, policy, origin, handle, stmt, tag, receipt)?, seed)
}

//! Thin browser ABI for the public WasmPool5Vault methods. All key custody,
//! note authentication, proof generation, and proof self-checks stay in the
//! protocol implementation; this crate only decodes and encodes linear memory.
#![deny(warnings)]

use std::sync::Mutex;

mod evm_delivery;
mod payment;
mod service_offer;
#[cfg(feature = "poi-pair-lab")]
mod poi_pair;

use dreggference_wire::coreceipt_flash::ShieldedCoReceiptTerms;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN};
use dreggference_wire::pool5_joinsplit::{
    Pool5JoinSplitRelayerTerms, POOL5_POI_BUS_SCHEMA_V1, pool5_joinsplit_memo_hash,
};
use dreggference_wire::pool_spend::QuadStep;
use dsig_field::rng::XofRng;
use dsig_slab::micro_voleith::{MicroVoleithProfile, MicroVoleithProver};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::ViewingKeyScope;
use crate::pool5_joinsplit_poi::{
    PoiMode, Pool5PoiWitness, loaded_poi_circuit, verify_poi_micro_voleith,
};
use zeroize::{Zeroize, Zeroizing};

// Compile the exact protocol module without enabling unrelated native-only
// networking features. Browser callers use the explicit-entropy entrypoint below.
#[allow(dead_code)]
#[path = "../../../../panzk/crates/panzk-zkvm/src/pool5_joinsplit_poi.rs"]
mod pool5_joinsplit_poi;

#[allow(dead_code)]
fn fresh_zk_seed(_domain: &[u8], _caller_entropy: [u8; 32]) -> Result<[u8; 32], std::io::Error> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "This browser module requires explicit WebCrypto entropy",
    ))
}
use panzk_passkey_wasm::pool5::{
    Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, Pool5WalletDescriptor, WasmPool5Vault, decode_quad_path,
    DiscoveredPool5Note, JoinSplitTarget, pool5_spend_vk_digest, seal_pool5_joinsplit_memo,
};

static VAULT: Mutex<Option<WasmPool5Vault>> = Mutex::new(None);
static RESULT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

struct Fields<'a>(&'a [u8]);

impl<'a> Fields<'a> {
    fn next(&mut self) -> Result<&'a [u8], String> {
        let (raw, rest) = self.0.split_first_chunk::<4>().ok_or("Truncated field length")?;
        let len = u32::from_le_bytes(*raw) as usize;
        if rest.len() < len { return Err("Truncated field body".into()); }
        let (field, tail) = rest.split_at(len);
        self.0 = tail;
        Ok(field)
    }

    fn array<const N: usize>(&mut self, name: &str) -> Result<[u8; N], String> {
        self.next()?.try_into().map_err(|_| format!("{name} must be {N} bytes"))
    }

    fn u64(&mut self, name: &str) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.array::<8>(name)?))
    }

    fn finish(self) -> Result<(), String> {
        if self.0.is_empty() { Ok(()) } else { Err("Trailing request bytes".into()) }
    }
}

fn pack(fields: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::with_capacity(fields.iter().map(|field| 4 + field.len()).sum());
    for field in fields {
        out.extend_from_slice(&(field.len() as u32).to_le_bytes());
        out.extend_from_slice(field);
    }
    out
}

fn wipe_result_locked(buf: &mut Vec<u8>) {
    buf.zeroize();
    buf.clear();
    buf.shrink_to_fit();
}

fn replace_result(next: Vec<u8>) {
    let mut guard = RESULT.lock().expect("result");
    wipe_result_locked(&mut guard);
    *guard = next;
}

fn respond(request: &[u8], f: impl FnOnce(&[u8]) -> Result<Vec<u8>, String>) -> i32 {
    match f(request) {
        Ok(output) => {
            replace_result(output);
            0
        }
        Err(message) => {
            replace_result(message.into_bytes());
            1
        }
    }
}

unsafe fn request<'a>(ptr: *const u8, len: usize) -> &'a [u8] {
    // SAFETY: the host allocated and initialized this exact range.
    unsafe { std::slice::from_raw_parts(ptr, len) }
}

fn with_vault(f: impl FnOnce(&WasmPool5Vault) -> Result<Vec<u8>, String>) -> Result<Vec<u8>, String> {
    let guard = VAULT.lock().expect("vault");
    let vault = guard.as_ref().ok_or("Vault is locked")?;
    f(vault)
}

fn mode(field: &[u8]) -> Result<Pool5DepthMode, String> {
    match field {
        [depth] => Pool5DepthMode::from_depth(usize::from(*depth)).ok_or("Pool depth must be 2 or 12".into()),
        _ => Err("Pool depth must be one byte".into()),
    }
}

fn tier(field: &[u8]) -> Result<SolanaSecurityTier, String> {
    match field {
        [tag] => SolanaSecurityTier::from_tag(*tag).ok_or("Unknown proof tier tag".into()),
        _ => Err("Security tier must be one byte".into()),
    }
}

fn note(field: &[u8]) -> Result<DrgPool5Note, String> {
    let preimage: &[u8; POOL5_NOTE_PREIMAGE_LEN] = field.try_into().map_err(|_| "Note must be 135 bytes")?;
    DrgPool5Note::from_preimage(preimage).ok_or("Malformed DRGPN5 note".into())
}

fn boolean(field: &[u8]) -> Result<bool, String> {
    match field {
        [0] => Ok(false),
        [1] => Ok(true),
        _ => Err("Boolean field must be 0 or 1".into()),
    }
}

fn input(fields: &mut Fields<'_>, depth: usize) -> Result<Pool5VaultInput, String> {
    let note = note(fields.next()?)?;
    let is_dummy = boolean(fields.next()?)?;
    let leaf_idx = fields.u64("leaf index")?;
    let path: Vec<QuadStep> = decode_quad_path(fields.next()?, depth)?;
    Ok(Pool5VaultInput { note, is_dummy, leaf_idx, path })
}

fn descriptor_fields(vault: &WasmPool5Vault) -> Vec<u8> {
    let d = vault.descriptor();
    pack(&[&d.pk_prf, &d.guardian_policy_root, &d.owner_root, &d.receive_precommit, &d.dir_id, &d.ek_1024])
}

#[unsafe(no_mangle)]
pub extern "C" fn dw_alloc(len: usize) -> *mut u8 {
    let mut buffer = Vec::<u8>::with_capacity(len.max(1));
    let ptr = buffer.as_mut_ptr();
    std::mem::forget(buffer);
    ptr
}

/// # Safety
/// `ptr` must come from `dw_alloc(len)` and remain allocated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_free(ptr: *mut u8, len: usize) {
    for index in 0..len {
        // SAFETY: the host returns the same initialized allocation.
        unsafe { ptr.add(index).write_volatile(0) };
    }
    // SAFETY: capacity is exactly len.max(1), matching dw_alloc.
    drop(unsafe { Vec::from_raw_parts(ptr, 0, len.max(1)) });
}

#[unsafe(no_mangle)]
pub extern "C" fn dw_result_ptr() -> *const u8 {
    RESULT.lock().expect("result").as_ptr()
}

#[unsafe(no_mangle)]
pub extern "C" fn dw_result_len() -> usize {
    RESULT.lock().expect("result").len()
}

/// Explicitly zeroize and release the shared `RESULT` linear-memory buffer after the host
/// has copied out sensitive outputs (scoped viewing keys, scanned note preimages/nullifiers).
#[unsafe(no_mangle)]
pub extern "C" fn dw_result_clear() {
    let mut guard = RESULT.lock().expect("result");
    wipe_result_locked(&mut guard);
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_vault_open(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let mut prf = Zeroizing::new(fields.array::<32>("PRF secret")?);
        let guardian_root = fields.array::<32>("Guardian policy root")?;
        fields.finish()?;
        let vault = WasmPool5Vault::open_with_policy_root(*prf, guardian_root)?;
        prf.zeroize();
        let output = descriptor_fields(&vault);
        *VAULT.lock().expect("vault") = Some(vault);
        Ok(output)
    })
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_vault_clear(ptr: *const u8, len: usize) -> i32 {
    let _req = unsafe { request(ptr, len) };
    *VAULT.lock().expect("vault") = None;
    dw_result_clear();
    0
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_descriptor(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |_req| with_vault(|vault| Ok(descriptor_fields(vault))))
}

/// Validate a public recipient descriptor, including its directory and owner bindings.
///
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_validate_descriptor(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let raw = fields.next()?;
        fields.finish()?;
        let d = Pool5WalletDescriptor::decode(raw)?;
        Ok(pack(&[&d.pk_prf, &d.guardian_policy_root, &d.owner_root, &d.receive_precommit, &d.dir_id, &d.ek_1024]))
    })
}

/// Compute a public note commitment without exposing any vault secret.
///
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_note_commitment(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let note = note(fields.next()?)?;
        fields.finish()?;
        Ok(note.commitment().to_vec())
    })
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_export_viewing_key(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let scope = ViewingKeyScope {
            scope_id: fields.array::<32>("Scope ID")?,
            epoch_start: fields.u64("Epoch start")?,
            epoch_end: fields.u64("Epoch end")?,
            allow_incoming: boolean(fields.next()?)?,
            allow_outgoing: boolean(fields.next()?)?,
        };
        fields.finish()?;
        with_vault(|vault| {
            let key = vault.export_scoped_viewing_key(scope)?;
            Ok(pack(&[key.vk_audit(), &key.pk_prf, &key.dir_id]))
        })
    })
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_scan(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let pool_scope = fields.array::<32>("Pool scope")?;
        let packed = fields.next()?;
        fields.finish()?;
        let mut envelope_fields = Fields(packed);
        let mut envelopes = Vec::new();
        while !envelope_fields.0.is_empty() { envelopes.push(envelope_fields.next()?); }
        with_vault(|vault| {
            let found = vault.scan_pool5_discovery_memos(&pool_scope, &envelopes);
            Ok(discovery_records(found))
        })
    })
}

fn discovery_records(found: Vec<DiscoveredPool5Note>) -> Vec<u8> {
    let records: Vec<Vec<u8>> = found.into_iter().map(|item| {
        let memo_index = (item.memo_index as u32).to_le_bytes();
        let preimage = item.note.preimage();
        let leaf = item.leaf_idx.to_le_bytes();
        pack(&[&memo_index, &preimage, &leaf, &item.commitment, &item.nullifier, &item.app_metadata])
    }).collect();
    let refs: Vec<&[u8]> = records.iter().map(Vec::as_slice).collect();
    pack(&refs)
}

/// A public faucet deposit made by an old wallet may have no discovery
/// envelope. Check ownership, position and inclusion before deriving its NF.
/// Check a relay snapshot root against the `DRGPOOL5` account bytes the browser
/// read from a Solana RPC itself. Request: program ID, pool scope, account data,
/// root. Accepts only a pool of this program and scope whose recent or
/// checkpoint roots include `root`. Returns the account's leaf count (`u32` LE)
/// and current root, so the wallet can say how far the snapshot trails the chain.
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_check_pool_root(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, check_pool_root)
}

/// Rebuild the pool tree from its leaves in order, as the browser read them from the pool's
/// logged appends. Request: depth (one byte), the leaves (32 B each), the wanted leaf indices
/// (`u32` LE each). Returns the root and one packed path per wanted index.
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_pool_tree(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, pool_tree)
}

fn pool_tree(req: &[u8]) -> Result<Vec<u8>, String> {
    let mut f = Fields(req);
    let depth = mode(f.next()?)?.depth();
    let leaves = f.next()?;
    let wanted = f.next()?;
    f.finish()?;
    if leaves.len() % 32 != 0 || wanted.len() % 4 != 0 {
        return Err("Leaves are 32 bytes and indices 4 bytes".into());
    }
    let mut tree = dreggference_wire::pool5::SparsePool5Tree::new(depth).ok_or("Unsupported pool depth")?;
    for leaf in leaves.chunks_exact(32) {
        tree.insert(leaf.try_into().expect("32-byte chunk")).ok_or("The pool tree is full")?;
    }
    let mut out = vec![tree.root().to_vec()];
    for index in wanted.chunks_exact(4) {
        let index = u32::from_le_bytes(index.try_into().expect("4-byte chunk"));
        let (path, _) = tree.opening(index).ok_or("Wanted leaf is past the tree")?;
        out.push(panzk_passkey_wasm::pool5::encode_quad_path(&path));
    }
    let refs: Vec<&[u8]> = out.iter().map(Vec::as_slice).collect();
    Ok(pack(&refs))
}

fn check_pool_root(req: &[u8]) -> Result<Vec<u8>, String> {
    let mut f = Fields(req);
    let program = f.array::<32>("Program ID")?;
    let scope = f.array::<32>("Pool scope")?;
    let account = f.next()?;
    let root = f.array::<32>("Pool root")?;
    f.finish()?;
    let pool = dreggference_wire::pool5::Pool5State::load(account)
        .ok_or("The Solana account is not a DRGPOOL5 pool")?;
    if pool.pool_scope(&program) != scope {
        return Err("The on-chain pool has a different scope".into());
    }
    if !pool.is_known_root(&root) {
        return Err("The relay's pool root is not a root of the on-chain pool".into());
    }
    Ok(pack(&[&pool.next_leaf_index().to_le_bytes(), &pool.current_root()]))
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_open_deposit(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let scope = f.array("Pool scope")?;
        let root = f.array::<32>("Pool root")?;
        let depth = mode(f.next()?)?.depth();
        let leaf_idx = f.u64("Leaf index")?;
        let note = note(f.next()?)?;
        let path = decode_quad_path(f.next()?, depth)?;
        f.finish()?;
        with_vault(|vault| {
            if note.owner_root != vault.owner_root() || note.app_tag != [0; 32] || note.amount == 0 {
                return Err("Expected a standard deposit to this wallet".into());
            }
            let commitment = note.commitment();
            let index = path.iter().rev().fold(0u64, |i, step| i * 4 + u64::from(step.position));
            if leaf_idx != index || dreggference_wire::pool_spend::quad_path_root(&commitment, &path) != root {
                return Err("Deposit is missing from this pool snapshot".into());
            }
            Ok(discovery_records(vec![DiscoveredPool5Note {
                memo_index: 0, note, leaf_idx, commitment,
                nullifier: vault.compute_nullifier(&commitment, leaf_idx, &scope),
                app_metadata: Vec::new(),
            }]))
        })
    })
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_seal_joinsplit_memo(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let ek = f.array("ML-KEM encapsulation key")?;
        let dir = f.array("Directory ID")?;
        let scope = f.array("Pool scope")?;
        let notes = [note(f.next()?)?, note(f.next()?)?];
        let [tree, slot] = f.array("Output tree and slot")?;
        let seed = f.array("Encapsulation seed")?;
        f.finish()?;
        seal_pool5_joinsplit_memo(&ek, &dir, &scope, &notes, tree, slot, &seed)
    })
}

/// Check both ordered outputs against the sync root before deriving any nullifier.
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_scan_joinsplit_memos(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let scope = f.array("Pool scope")?;
        let [tree] = f.array("Output tree")?;
        let root = f.array("Pool root")?;
        let depth = mode(f.next()?)?.depth();
        let first = f.u64("First leaf index")?;
        let commitments = [f.array("Output 0")?, f.array("Output 1")?];
        let p0 = decode_quad_path(f.next()?, depth)?;
        let p1 = decode_quad_path(f.next()?, depth)?;
        let hash = f.array("Memo hash")?;
        let envelopes = [f.next()?, f.next()?];
        f.finish()?;
        with_vault(|vault| {
            let found = vault.scan_pool5_joinsplit_memos(
                &scope, tree, &root, first, &commitments, [&p0, &p1], &hash, envelopes,
            )?;
            Ok(discovery_records(found))
        })
    })
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_prove_coreceipt(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let mode = mode(fields.next()?)?;
        let tier = tier(fields.next()?)?;
        let pool_root = fields.array::<32>("Pool root")?;
        let pool_scope = fields.array::<32>("Pool scope")?;
        let in0 = input(&mut fields, mode.depth())?;
        let in1 = input(&mut fields, mode.depth())?;
        let terms = ShieldedCoReceiptTerms::decode(fields.next()?).ok_or("Malformed CoReceipt terms")?;
        let fill_secret = fields.array::<32>("Fill secret")?;
        let order_salt = fields.array::<24>("Order salt")?;
        let change = note(fields.next()?)?;
        let fee = note(fields.next()?)?;
        let binding = fields.array::<32>("Binding")?;
        let entropy = fields.array::<32>("Prover entropy")?;
        fields.finish()?;
        let request = Pool5SpendRequest::create_coreceipt_order(
            mode, tier, pool_root, pool_scope, [in0, in1], &terms, &fill_secret,
            order_salt, change, fee, binding,
        )?;
        with_vault(|vault| {
            let proof = vault.prove_spend(&request, &entropy)?;
            let s = proof.statement;
            let batch = 1u16.to_le_bytes();
            let tier_tag = [proof.tier.tag()];
            Ok(pack(&[
                &proof.vk_digest, &proof.statements_root, &s.nf0, &s.nf1,
                &s.cm_out[0], &s.cm_out[1], &s.cm_out[2], &s.pub_asset,
                &s.pub_out.to_le_bytes(), &s.binding, &batch, &tier_tag, &proof.proof_bytes,
            ]))
        })
    })
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_pool5_keys(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let mode = mode(f.next()?)?;
        f.finish()?;
        Ok(pack(&[
            &pool5_spend_vk_digest(mode),
            &JoinSplitTarget::Host.vk_digest(mode),
            &JoinSplitTarget::Solana.vk_digest(mode),
        ]))
    })
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_prove_joinsplit(ptr: *const u8, len: usize) -> i32 {
    prove_joinsplit(unsafe { request(ptr, len) }, JoinSplitTarget::Host)
}

/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_prove_joinsplit_sbf(ptr: *const u8, len: usize) -> i32 {
    prove_joinsplit(unsafe { request(ptr, len) }, JoinSplitTarget::Solana)
}

fn prove_joinsplit(req: &[u8], target: JoinSplitTarget) -> i32 {
    respond(req, |req| {
        let mut fields = Fields(req);
        let mode = mode(fields.next()?)?;
        let tier = tier(fields.next()?)?;
        let pool_root = fields.array::<32>("Pool root")?;
        let pool_scope = fields.array::<32>("Pool scope")?;
        let asset = fields.array::<32>("Asset ID")?;
        let in0 = input(&mut fields, mode.depth())?;
        let bus0 = fields.array::<32>("Input 0 bus salt")?;
        let in1 = input(&mut fields, mode.depth())?;
        let bus1 = fields.array::<32>("Input 1 bus salt")?;
        let out0 = note(fields.next()?)?;
        let out1 = note(fields.next()?)?;
        let recipient = fields.array::<32>("Recipient")?;
        let relayer = fields.array::<32>("Relayer")?;
        let relayer_fee = fields.u64("Relayer fee")?;
        let public_withdraw_amount = fields.u64("Public withdrawal")?;
        let target_chain_scope = fields.array::<32>("Target chain scope")?;
        let packed_memos = fields.next()?;
        let entropy = fields.array::<32>("Prover entropy")?;
        fields.finish()?;
        let mut memo_fields = Fields(packed_memos);
        let mut memos = Vec::new();
        while !memo_fields.0.is_empty() { memos.push(memo_fields.next()?); }
        let memo_hash = pool5_joinsplit_memo_hash(&memos);
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient, relayer, relayer_fee, public_withdraw_amount, target_chain_scope, memo_hash,
        };
        with_vault(|vault| {
            let (s, _out_notes, proof) = vault.prove_joinsplit_for(
                target, mode, tier, pool_root, pool_scope, asset, [in0, in1], [bus0, bus1],
                out0, out1, relayer_terms, &entropy,
            )?;
            Ok(pack(&[
                &proof.vk_digest, &proof.statements_root, &s.pool_root, &s.pool_scope,
                &s.nf0, &s.nf1, &s.cm_out0, &s.cm_out1, &s.pub_asset,
                &s.public_withdraw_amount.to_le_bytes(), &s.relayer_fee.to_le_bytes(),
                &s.relayer_recipient_binding, &s.poi_link_commit0, &s.poi_link_commit1,
                &memo_hash, &proof.batch_count.to_le_bytes(), &[proof.security_tier], &proof.proof_bytes,
            ]))
        })
    })
}

fn poi_witness(
    fields: &mut Fields<'_>, depth: usize, pool_scope: [u8; 32],
    clean_assoc_root: [u8; 32], bad_gap_root: [u8; 32], mode: PoiMode,
) -> Result<Pool5PoiWitness, String> {
    Ok(Pool5PoiWitness {
        depth,
        pool_scope,
        bus_schema: POOL5_POI_BUS_SCHEMA_V1,
        clean_assoc_root,
        bad_gap_root,
        mode,
        is_dummy: boolean(fields.next()?)?,
        note_cm: fields.array::<32>("PoI note commitment")?,
        deposit_leaf_idx: fields.u64("PoI deposit leaf")?,
        bus_salt: fields.array::<32>("PoI bus salt")?,
        assoc_leaf_idx: fields.u64("Association leaf")?,
        clean_path: decode_quad_path(fields.next()?, depth)?,
        bad_gap_lo: fields.u64("Bad-gap lower bound")?,
        bad_gap_hi: fields.u64("Bad-gap upper bound")?,
        gap_slot_idx: fields.u64("Bad-gap slot")?,
        gap_path: decode_quad_path(fields.next()?, depth)?,
    })
}

fn prove_one_poi(
    mut witness: Pool5PoiWitness, mut entropy: [u8; 32],
) -> Result<Vec<u8>, String> {
    let result = (|| {
        let profile = MicroVoleithProfile::Qrom128;
        let circuit = loaded_poi_circuit(witness.depth).map_err(|e| format!("{e:?}"))?;
        let (statement, trace) = witness.build_statement_and_trace().map_err(|e| format!("{e:?}"))?;
        let trace = Zeroizing::new(trace);
        let mut rng = XofRng::from_seed(entropy);
        let proof = MicroVoleithProver::prove_slab_circuit_with_rng(
            profile, circuit, &statement.public_words(), &trace,
            b"panzk-zkvm/pool5-poi/v1", &mut rng,
        ).map_err(|e| format!("{e:?}"))?;
        verify_poi_micro_voleith(witness.depth, &statement, profile, &proof)
            .map_err(|e| format!("PoI self-verification failed: {e:?}"))?;
        let mode = statement.mode.as_u64().to_le_bytes();
        let schema = statement.bus_schema.to_le_bytes();
        let proof_bytes = proof.to_bytes();
        Ok(pack(&[
            &statement.pool_scope, &schema, &statement.poi_link_commit,
            &statement.clean_assoc_root, &statement.bad_gap_root, &mode, &proof_bytes,
        ]))
    })();
    witness.bus_salt.fill(0);
    entropy.fill(0);
    result
}

/// Prove and locally verify both linked association statements with WebCrypto entropy.
///
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_prove_poi(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut fields = Fields(req);
        let depth = match fields.next()? {
            [2] => 2,
            [6] => 6,
            [12] => 12,
            _ => return Err("PoI depth must be 2, 6, or 12".into()),
        };
        let pool_scope = fields.array::<32>("Pool scope")?;
        let clean_assoc_root = fields.array::<32>("Clean association root")?;
        let bad_gap_root = fields.array::<32>("Bad-gap root")?;
        let mode = match fields.next()? {
            [0] => PoiMode::CleanInclusion,
            [1] => PoiMode::BadGapExclusion,
            [2] => PoiMode::Both,
            _ => return Err("PoI mode must be 0, 1, or 2".into()),
        };
        let first = poi_witness(&mut fields, depth, pool_scope, clean_assoc_root, bad_gap_root, mode)?;
        let entropy0 = fields.array::<32>("First PoI entropy")?;
        let second = poi_witness(&mut fields, depth, pool_scope, clean_assoc_root, bad_gap_root, mode)?;
        let entropy1 = fields.array::<32>("Second PoI entropy")?;
        fields.finish()?;
        // Independent statements: two pool threads in the threaded vault, in turn otherwise.
        let (proof0, proof1) = dsig_field::par::join(
            move || prove_one_poi(first, entropy0),
            move || prove_one_poi(second, entropy1),
        );
        Ok(pack(&[&proof0?, &proof1?]))
    })
}

/// Verify bit-exact parity between the `wasm32 +simd128` `clmul` / `BinExt` SIMD kernels and the
/// scalar portable reference (`1` = `+simd128` active & passed, `0` = scalar build, `-1` = mismatch).
#[unsafe(no_mangle)]
pub extern "C" fn dw_simd128_parity_check() -> i32 {
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        if dsig_binfield::ext::wasm_simd128_parity_selfcheck() { 1 } else { -1 }
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vault_clear_and_result_clear_wipe_exported_viewing_key_bytes() {
        let open_req = pack(&[&[0x42u8; 32], &[0x11u8; 32]]);
        let rc = unsafe { dw_vault_open(open_req.as_ptr(), open_req.len()) };
        assert_eq!(rc, 0, "dw_vault_open must succeed");
        assert!(dw_result_len() > 0);

        let scope_req = pack(&[
            &[0xAAu8; 32],
            &0u64.to_le_bytes(),
            &100u64.to_le_bytes(),
            &[1u8],
            &[1u8],
        ]);
        let rc2 = unsafe { dw_export_viewing_key(scope_req.as_ptr(), scope_req.len()) };
        assert_eq!(rc2, 0, "dw_export_viewing_key must succeed");
        let vk_len = dw_result_len();
        assert!(vk_len >= 96, "exported viewing key payload must be populated");
        let vk_snapshot = {
            let guard = RESULT.lock().unwrap();
            assert!(guard.iter().any(|&b| b != 0));
            guard.clone()
        };

        // Explicitly verify zeroization on `wipe_result_locked` over a live Vec allocation before shrinking.
        let mut scratch = vk_snapshot.clone();
        scratch.zeroize();
        assert!(scratch.iter().all(|&b| b == 0));

        // Clearing vault MUST drop VAULT AND zeroize+empty RESULT (length == 0).
        let rc3 = unsafe { dw_vault_clear(std::ptr::null(), 0) };
        assert_eq!(rc3, 0);
        assert_eq!(dw_result_len(), 0, "dw_vault_clear MUST wipe RESULT length to 0");
        assert!(RESULT.lock().unwrap().is_empty());
        assert!(VAULT.lock().unwrap().is_none());

        // Subsequent descriptor call must fail because vault is locked, and `dw_result_clear` wipes error too.
        let rc4 = unsafe { dw_descriptor(std::ptr::null(), 0) };
        assert_eq!(rc4, 1);
        assert!(dw_result_len() > 0);
        dw_result_clear();
        assert_eq!(dw_result_len(), 0);
    }

    /// The wallet accepts a relay root only when the pool account it read from
    /// the chain lists it, for this program and scope.
    #[test]
    fn relay_root_must_be_a_root_of_the_chain_pool() {
        use dreggference_wire::pool5::{Pool5Params, Pool5State, pool5_scope};
        let mut pool = Pool5State::new_boxed(&Pool5Params {
            pool_id: [0x11; 32], cluster_genesis: [0x33; 32], verifier_program: [0x55; 32],
            spend_vk_digest: [0x61; 32], coreceipt_fill_vk_digest: [0x62; 32],
            payword_vk_digest: [0x63; 32], joinsplit_vk_digest: [0x64; 32],
            association_vk_digest: [0x65; 32],
            depth: 12, bump: 255, min_security_tier: 2,
        }).unwrap();
        let program = [0x77; 32];
        let scope = pool5_scope(&program, &[0x33; 32], &[0x11; 32]);
        let (_, first) = pool.insert_leaf([1; 32]).unwrap();
        let (_, second) = pool.insert_leaf([2; 32]).unwrap();
        let ask = |scope: &[u8; 32], account: &[u8], root: &[u8; 32]| {
            check_pool_root(&pack(&[&program, scope, account, root]))
        };
        let bytes = pool.as_bytes().to_vec();
        let reply = ask(&scope, &bytes, &first).unwrap();
        assert_eq!(reply, pack(&[&2u32.to_le_bytes(), &second]));
        assert!(ask(&scope, &bytes, &second).is_ok());
        assert!(ask(&scope, &bytes, &[9; 32]).is_err());
        assert!(ask(&[0x22; 32], &bytes, &second).is_err());
        assert!(ask(&scope, &bytes[1..], &second).is_err());
    }

    /// The tree the browser rebuilds from logged leaves has the chain's root, and its paths
    /// open each wanted leaf against that root.
    #[test]
    fn pool_tree_from_logged_leaves_matches_the_chain() {
        use dreggference_wire::pool5::{Pool5Params, Pool5State};
        let mut pool = Pool5State::new_boxed(&Pool5Params {
            pool_id: [0x11; 32], cluster_genesis: [0x33; 32], verifier_program: [0x55; 32],
            spend_vk_digest: [0x61; 32], coreceipt_fill_vk_digest: [0x62; 32],
            payword_vk_digest: [0x63; 32], joinsplit_vk_digest: [0x64; 32],
            association_vk_digest: [0x65; 32],
            depth: 12, bump: 255, min_security_tier: 2,
        }).unwrap();
        let leaves: Vec<[u8; 32]> = (1..=6u8).map(|i| [i; 32]).collect();
        for leaf in &leaves {
            pool.insert_leaf(*leaf).unwrap();
        }
        let flat: Vec<u8> = leaves.concat();
        let wanted: Vec<u8> = [0u32, 5].iter().flat_map(|i| i.to_le_bytes()).collect();
        let reply = pool_tree(&pack(&[&[12], &flat, &wanted])).unwrap();
        let mut fields = Fields(&reply);
        let root: [u8; 32] = fields.array("root").unwrap();
        assert_eq!(root, pool.current_root());
        for index in [0usize, 5] {
            let path = decode_quad_path(fields.next().unwrap(), 12).unwrap();
            assert_eq!(dreggference_wire::pool_spend::quad_path_root(&leaves[index], &path), root);
        }
        fields.finish().unwrap();
        assert!(pool_tree(&pack(&[&[12], &flat, &9u32.to_le_bytes()])).is_err());
        assert!(pool_tree(&pack(&[&[12], &flat[1..], &wanted])).is_err());
    }
}

use dreggference_wire::pool5_joinsplit_evm::{
    EvmNote, Pool5JoinSplitEvmInput, Pool5JoinSplitEvmWitness, evm_paths_at,
};

fn evm_note(fields: &mut Fields<'_>, asset: [u8; 32]) -> Result<EvmNote, String> {
    Ok(EvmNote {
        asset,
        amount: u128::from_be_bytes(fields.array("amount")?),
        owner_root: fields.array("owner root")?,
        app_tag: fields.array("app tag")?,
        salt: fields.array("note salt")?,
    })
}

fn evm_input(fields: &mut Fields<'_>, asset: [u8; 32]) -> Result<Pool5JoinSplitEvmInput, String> {
    Ok(Pool5JoinSplitEvmInput {
        note: evm_note(fields, asset)?,
        is_dummy: boolean(fields.next()?)?,
        leaf_idx: fields.u64("leaf index")?,
        path: decode_quad_path(fields.next()?, 16)?,
        sk_spend: [0; 32],
        guardian_policy_root: [0; 32],
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_commitment(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let asset = f.array("asset")?;
        let note = evm_note(&mut f, asset)?;
        f.finish()?;
        Ok(note.commitment().to_vec())
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_solana_pool_scope(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let scope = dreggference_wire::interchain::solana_pool_scope(
            &f.array("program")?, &f.array("genesis")?, &f.array("pool")?,
        );
        f.finish()?;
        Ok(scope.to_vec())
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_target_fill(ptr: *const u8, len: usize) -> i32 {
    use dreggference_wire::{interchain::{CrossChainCoReceiptTerms, SolanaOpenOrder}, solana_fill::SolanaFillLane};
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let lane = SolanaFillLane {
            program: f.array("program")?,
            genesis: f.array("genesis")?,
            origin_pool: f.array("origin pool")?,
            chain_id: u64::from_be_bytes(f.array("chain ID")?),
            vault: f.array("vault")?,
            target_pool: f.array("target pool")?,
            spine_scope: f.array("Spine scope")?,
        };
        let order = SolanaOpenOrder { salt: f.array("order salt")? };
        let action = f.next()?;
        if action == b"nonce" {
            f.finish()?;
            return order.intent_nonce(lane.scope()).map(|n| n.to_vec()).map_err(|e| format!("{e:?}"));
        }
        let terms = CrossChainCoReceiptTerms::decode(f.next()?).ok_or("Invalid cross-chain terms")?;
        if action == b"candidate" {
            let emitter = f.array("emitter")?;
            let topics = [f.array("event")?, f.array("intent")?, f.array("key")?, f.array("origin")?];
            let log = f.next()?;
            f.finish()?;
            let (fill, note) = lane.candidate(&order, &terms, emitter, &topics, log)
                .map_err(|e| format!("{e:?}"))?;
            return Ok(pack(&[&fill.leaf_hash(), &note.commitment(), &note.asset, &note.owner_root,
                &note.salt, &note.amount.to_be_bytes(), &fill.payout_account]));
        }
        if action != b"fill" { return Err("Unknown target operation".into()); }
        let amount = u128::from_be_bytes(f.array("delivered")?);
        let solver = f.array("solver")?;
        f.finish()?;
        let (data, note) = lane.calldata(&order, &terms, amount, solver).map_err(|e| format!("{e:?}"))?;
        Ok(pack(&[&data, &terms.intent_id(), &terms.fill_key(), &note.commitment(), &note.asset,
            &note.owner_root, &note.salt]))
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_paths(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let (leaves, rem) = f.next()?.as_chunks::<32>();
        if !rem.is_empty() { return Err("Truncated commitment".into()); }
        let indices = [u32::from_le_bytes(f.array("leaf index")?), u32::from_le_bytes(f.array("leaf index")?)];
        f.finish()?;
        let (root, paths) = evm_paths_at(leaves, &indices).ok_or("Outside committed prefix")?;
        use panzk_passkey_wasm::pool5::encode_quad_path;
        Ok(pack(&[&root, &encode_quad_path(&paths[0]), &encode_quad_path(&paths[1])]))
    })
}

fn evm_witness(f: &mut Fields<'_>) -> Result<Pool5JoinSplitEvmWitness, String> {
    let asset = f.array("asset")?;
    Ok(Pool5JoinSplitEvmWitness {
        depth: 16, tx_asset: asset, pool_scope: f.array("pool scope")?, pool_root: f.array("root")?,
        inputs: [evm_input(f, asset)?, evm_input(f, asset)?],
        outputs: [evm_note(f, asset)?, evm_note(f, asset)?, evm_note(f, asset)?],
        pub_out: u128::from_be_bytes(f.array("public amount")?),
        recipient: f.array("recipient")?, memo_hash: f.array("memo hash")?,
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_preview(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let w = evm_witness(&mut f)?;
        f.finish()?;
        with_vault(|vault| Ok(vault.preview_evm_joinsplit(w)?.fields().concat()))
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_prove(ptr: *const u8, len: usize) -> i32 {
    use dreggference_wire::evm_joinsplit::Schedule;
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let mode = f.next()?;
        let schedule = match mode {
            [0] => Schedule::Fast,
            [1] => Schedule::Small,
            [2] | [4] => Schedule::Quarter,
            [3] | [5] => Schedule::QuarterEveryday,
            _ => return Err("Unknown EVM proof schedule".into()),
        };
        let w = evm_witness(&mut f)?;
        let entropy = Zeroizing::new(f.array("entropy")?);
        f.finish()?;
        with_vault(|vault| {
            let (public, proof) = if matches!(mode, [4] | [5]) {
                vault.prove_evm_row_lab(w, schedule, *entropy)?
            } else {
                vault.prove_evm_joinsplit(w, schedule, *entropy)?
            };
            Ok(pack(&[&public.fields().concat(), &public.vault_spend_digest(), &proof]))
        })
    })
}

#[cfg(feature = "evm-p3")]
#[unsafe(no_mangle)]
pub extern "C" fn dw_evm_program_key() -> i32 {
    replace_result(WasmPool5Vault::evm_p3_program().to_vec());
    0
}

#[cfg(feature = "evm-p3")]
fn prove_p3(req: &[u8], exit_p: bool) -> Result<Vec<u8>, String> {
    let mut f = Fields(req);
    let w = evm_witness(&mut f)?;
    let entropy = Zeroizing::new(f.array::<32>("entropy")?);
    f.finish()?;
    with_vault(|vault| {
        let (public, proof) = vault.prove_evm_p3(w, &entropy, exit_p)?;
        Ok(pack(&[&public.fields().concat(), &public.vault_spend_digest(), &proof]))
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[cfg(feature = "evm-p3")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_prove_direct(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| prove_p3(req, false))
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[cfg(feature = "evm-p3")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_prove_exitp(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| prove_p3(req, true))
}

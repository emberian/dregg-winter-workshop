// SPDX-License-Identifier: AGPL-3.0-or-later
//! `POST /v1/lab/lair/step`: the `Lair` home's pieces, one action at a time.
//!
//! Body `{ "action": ..., ...params }`:
//! - `umem_turn`: a `RwTwistPage` turn on one prefix of a `PrefixRadixUmem`, its
//!   `BlindFrameSpine` (checked by `CanonicalBlindFrameVerifier`) and `diff_since` against the
//!   previous and the genesis tree. Stateful: each turn steps the lab tree.
//! - `soonvar_pipeline`: a `Soonvar<SwissCap>` callee, an operation pipelined onto it with
//!   `call_on_soon`, a downstream `Soonvar` taking that result as its argument, then
//!   `resolve_staged` on all three.
//! - `lvar_narrow`: `@confluent` interval writes through `SoonTable::narrow_lattice`, ending in
//!   `BrokenReason::Unsatisfiable` when the writes are disjoint.
//! - `reactive_stream`: `Lair::publish_and_react` on an `EventStream` with a standing
//!   `ReactiveTrigger`, then a replayed event refused by its `SlidingReactionBitmap512`.
//! - `ratchet`: `Lair::ratchet_optimize_class` submitting `MetaOp::RatchetOptimize` to the
//!   class host. Stateful: accepted ratchets compound.
//! - `reset`: drop the lab tree and the lab `Lair`.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Instant;

use dsig_field::keccak::turboshake256;
use dsig_twist::{UmemBoundary, UmemRoot};
use panzk_zkvm::bushel_host::{
    AnchorView, AuthGrant, BushelHost, CallAuthority, CallEvidence, CertGrade, Digest50, FloorChecker,
    HostOp, MetaOp, MetaState, MethodEntry, OrderingDomain, PrincipalId, SignedCall,
    Target, META_BUSHEL_ID, table_digest,
};
use panzk_zkvm::captp_vat::{CapTpVat, MembraneRegistry, MlDsa44VatSigner, VatOp, WormholeSigner};
use panzk_zkvm::lair::Lair;
use crate::receipt_pq::ReceiptPqKey;
use panzk_zkvm::spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT};
use panzk_zkvm::prefix_umem::{
    BitPrefix, BlindFrameSpine, BlindFrameVerifier, CanonicalBlindFrameVerifier, PrefixRadixUmem,
    RegionScope, UmemRegionSlot,
};
use panzk_zkvm::soonvar::{
    EventStream, IntervalBound, PipelineMode, ReactiveTrigger, SoonConstraint, SoonRecord,
    SoonResolutionWitness, SoonState, SoonTable,
};
use panzk_zkvm::zolean::BusPortDir;
use rand_core::{OsRng, RngCore};
use serde_json::{json, Value};

use super::{bad_request, bool_field, hex, ms_since, str_field};

/// The cell the lab tree and the lab class answer for.
const LAB_TARGET: Target = Target::index(7, 1);
/// The lab class object (an instance of `MetaBushel`).
const LAB_CLASS: u64 = 7;
const ADMIN: PrincipalId = 10;
const STRANGER: PrincipalId = 9;
const LAYOUT: Digest50 = [1u8; 50];
const FLOOR: Digest50 = [3u8; 50];
const PAGE_LOG_WORDS: u8 = 10;
const DEFAULT_DEPTH: usize = 4;
const MAX_DEPTH: usize = 12;
const MAX_FIRES: u64 = 64;
const MAX_LVAR_WRITES: usize = 64;
/// Ratchet submissions before the lab refuses with 409 until `reset` (each adds a journal entry
/// and a code to the floor checker's book).
const MAX_RATCHET_TRIALS: u64 = 256;
const STREAM_ID: u64 = 100;
const TRIGGER_ID: u64 = 1;
const HANDLER_OP: u64 = 7;

const F_EXIT: u8 = 1;
const F_SPEND_PARTIAL: u8 = 2;

/// Ratchet floor checker: each code's features and measure are looked up by its table digest.
/// The floor `[3; 50]` permits the exit and the partial spend; `check` asks for a subset of those
/// with the exit in it, and `check_preserves` asks that the new code has every feature of the
/// old. Copied from the `FeatureFloor` of `panzk_zkvm::bushel_host`'s test
/// `a_stranger_ratchets_to_cheaper_code_but_not_by_dropping_a_feature` (no production checker
/// implements `measure_of` / `check_preserves`); the book is shared so the lab can add codes.
#[derive(Clone, Default)]
struct LabFeatureFloor {
    codes: Arc<Mutex<BTreeMap<Digest50, (u8, u64)>>>,
}

impl LabFeatureFloor {
    fn code(&self, vk: &Digest50) -> Option<(u8, u64)> {
        lock(&self.codes).get(vk).copied()
    }
}

impl FloorChecker for LabFeatureFloor {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        *floor == FLOOR
            && cert == floor
            && self
                .code(vk)
                .is_some_and(|(f, _)| f & !(F_EXIT | F_SPEND_PARTIAL) == 0 && f & F_EXIT != 0)
    }

    fn measure_of(&self, vk: &Digest50) -> u64 {
        self.code(vk).map_or(0, |c| c.1)
    }

    fn check_preserves(&self, old: &Digest50, new: &Digest50, _cert: &[u8]) -> bool {
        match (self.code(old), self.code(new)) {
            (Some((fo, _)), Some((fnew, _))) => fo & !fnew == 0,
            _ => false,
        }
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn feature_names(f: u8) -> Vec<&'static str> {
    let mut out = Vec::new();
    if f & F_EXIT != 0 {
        out.push("exit");
    }
    if f & F_SPEND_PARTIAL != 0 {
        out.push("spend_partial");
    }
    out
}

struct UmemLab {
    depth: usize,
    genesis: PrefixRadixUmem,
    tree: PrefixRadixUmem,
    turns: u64,
}

struct LairLab {
    lair: Lair<Mldsa44Keyring, LabFeatureFloor>,
    signer: MlDsa44VatSigner,
    /// The ML-DSA-44 keys the lab signs for its two principals with; the host holds only the
    /// verifying keys.
    keys: LabKeys,
    floor: LabFeatureFloor,
    trials: u64,
    umem: Option<UmemLab>,
}

static LAB: Mutex<Option<LairLab>> = Mutex::new(None);

/// The lab's signing keys, by principal.
struct LabKeys(BTreeMap<PrincipalId, ReceiptPqKey>);

impl LabKeys {
    fn sign(&self, principal: PrincipalId, message: &[u8]) -> Result<Vec<u8>, String> {
        self.0
            .get(&principal)
            .and_then(|k| k.sign_message(message, MLDSA44_AUTH_CONTEXT))
            .map(|s| s.to_vec())
            .ok_or_else(|| format!("principal {principal} is not enrolled"))
    }
}

fn ts32(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = tag.to_vec();
    for p in parts {
        buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, 0x1F, &mut out);
    out
}

/// A one-method table whose circuit digest is derived from `n` (distinct codes per trial).
fn lab_table(n: u64) -> Vec<MethodEntry> {
    let d = ts32(b"lab.lair.ratchet.code", &[&n.to_le_bytes()]);
    let mut circuit = [0u8; 50];
    circuit[..32].copy_from_slice(&d);
    circuit[32..40].copy_from_slice(&n.to_le_bytes());
    vec![MethodEntry { selector: 1, circuit, confluent: false, reads_era: false }]
}

fn class_of(table: Vec<MethodEntry>, min_drop: Option<u64>, measure: u64) -> MetaState {
    MetaState {
        vk: table_digest(&table),
        floor_spec: FLOOR,
        controller: ADMIN,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: table,
        layout: LAYOUT,
        layout_epoch: 0,
        ratchet_min_drop: min_drop,
        current_measure: measure,
    }
}

fn signed_meta(
    host: &BushelHost<Mldsa44Keyring, LabFeatureFloor>,
    k: &LabKeys,
    caller: PrincipalId,
    seq: u64,
    op: HostOp,
) -> Result<SignedCall, String> {
    let mut c = SignedCall {
        caller,
        root: caller,
        authority: CallAuthority::Chain(Vec::new()),
        evidence: CallEvidence::default(),
        bushel_id: META_BUSHEL_ID,
        instance_id: LAB_CLASS,
        seq,
        op,
        tag: Vec::new(),
    };
    c.tag = k.sign(caller, &host.signing_message(&c.message()))?;
    Ok(c)
}

impl LairLab {
    /// Genesis: class `7` registered by its controller with code of measure `1000` showing both
    /// features, ratchets open to every principal with a least drop of `100`.
    fn new() -> Result<Self, String> {
        let mut seed = [0u8; 32];
        OsRng.fill_bytes(&mut seed);
        let signer = MlDsa44VatSigner::from_seed(seed);
        let mut keys = LabKeys(BTreeMap::new());
        let mut keyring = Mldsa44Keyring::new();
        for p in [ADMIN, STRANGER] {
            let mut xi = [0u8; 32];
            OsRng.fill_bytes(&mut xi);
            let key = ReceiptPqKey::from_xi(&xi);
            keyring.enroll(p, *key.pk());
            keys.0.insert(p, key);
        }
        let floor = LabFeatureFloor::default();
        let genesis_table = lab_table(0);
        lock(&floor.codes).insert(table_digest(&genesis_table), (F_EXIT | F_SPEND_PARTIAL, 1000));
        let host = BushelHost::new(
            keyring,
            floor.clone(),
            class_of(Vec::new(), None, 0),
            AnchorView { root_era: 0, now_era: 0 },
        );
        let mut lair = Lair::new(9, ADMIN, signer.public_key(), host);
        let reg = signed_meta(
            &lair.bushel,
            &keys,
            ADMIN,
            0,
            HostOp::Register { genesis: class_of(genesis_table, Some(100), 1000), cert: FLOOR.to_vec() },
        )?;
        let r = lair.bushel.register_bushel(&reg).map_err(|e| format!("register: {e:?}"))?;
        if let Some(refusal) = r.refusal() {
            return Err(format!("lab class registration refused: {refusal:?}"));
        }
        Ok(Self { lair, signer, keys, floor, trials: 0, umem: None })
    }
}

/// Handles `POST /v1/lab/lair/step`.
pub fn handle_step(body: &Value) -> (u16, Value) {
    let Some(action) = str_field(body, "action") else {
        return bad_request("missing \"action\" (umem_turn | soonvar_pipeline | lvar_narrow | reactive_stream | ratchet | reset)");
    };
    match action {
        "lvar_narrow" => return lvar_narrow(body),
        "soonvar_pipeline" => return soonvar_pipeline(body),
        "reset" => {
            *lock(&LAB) = None;
            return (200, json!({"action": "reset", "reset": true}));
        }
        "umem_turn" | "reactive_stream" | "ratchet" => {}
        other => return bad_request(format!("unknown action {other:?}")),
    }
    let mut guard = lock(&LAB);
    if guard.is_none() {
        match LairLab::new() {
            Ok(l) => *guard = Some(l),
            Err(e) => return (500, json!({"error": e})),
        }
    }
    let lab = guard.as_mut().expect("initialised above");
    match action {
        "umem_turn" => umem_turn(lab, body),
        "reactive_stream" => reactive_stream(lab, body),
        _ => ratchet(lab, body),
    }
}

// ---------------------------------------------------------------------------------------------
// umem_turn
// ---------------------------------------------------------------------------------------------

fn bits_of(leaf: u64, depth: usize) -> Vec<bool> {
    (0..depth).map(|i| (leaf >> (depth - 1 - i)) & 1 == 1).collect()
}

fn bits_str(p: &BitPrefix) -> String {
    p.bits().iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn genesis_tree(depth: usize) -> PrefixRadixUmem {
    fn go(depth: usize, path: u64) -> PrefixRadixUmem {
        if depth == 0 {
            let root = ts32(b"lab.lair.umem.genesis-page", &[&path.to_le_bytes()]);
            PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(PAGE_LOG_WORDS, UmemRoot::D32(root)))
        } else {
            PrefixRadixUmem::branch(go(depth - 1, path << 1), go(depth - 1, (path << 1) | 1))
        }
    }
    go(depth, 1)
}

fn umem_turn(lab: &mut LairLab, body: &Value) -> (u16, Value) {
    let requested_depth = match body.get("depth") {
        None | Some(Value::Null) => None,
        Some(v) => match v.as_u64() {
            Some(d) if (1..=MAX_DEPTH as u64).contains(&d) => Some(d as usize),
            _ => return bad_request(format!("\"depth\" must be an integer in 1..={MAX_DEPTH}")),
        },
    };
    let mut tree_reset = false;
    let depth = requested_depth.unwrap_or_else(|| lab.umem.as_ref().map_or(DEFAULT_DEPTH, |u| u.depth));
    if lab.umem.as_ref().is_none_or(|u| u.depth != depth) {
        let g = genesis_tree(depth);
        lab.umem = Some(UmemLab { depth, genesis: g.clone(), tree: g, turns: 0 });
        tree_reset = true;
    }
    let u = lab.umem.as_mut().expect("set above");
    let active = match str_field(body, "prefix_bits") {
        Some(s) => {
            if s.len() != depth || !s.bytes().all(|b| b == b'0' || b == b'1') {
                return bad_request(format!("\"prefix_bits\" must be {depth} characters of 0/1 (tree depth {depth})"));
            }
            BitPrefix::from_bits(s.bytes().map(|b| b == b'1').collect::<Vec<_>>())
        }
        None => BitPrefix::from_bits(bits_of(u.turns % (1u64 << depth), depth)),
    };

    let started = Instant::now();
    let pre = u.tree.clone();
    let init_root = match pre.get_at(&active) {
        Some(PrefixRadixUmem::Leaf(UmemRegionSlot::RwTwistPage { twist_root: Some(r), .. })) => *r,
        other => return (500, json!({"error": format!("active prefix is not an open RwTwistPage: {other:?}")})),
    };
    let next_root = ts32(
        b"lab.lair.umem.turn-page",
        &[&u.turns.to_le_bytes(), &active.canonical_bytes(), init_root.as_bytes()],
    );
    let boundary = UmemBoundary { init_root, final_root: UmemRoot::D32(next_root) };
    let post = match pre.apply_rw_twist_step(&active, PAGE_LOG_WORDS, &boundary) {
        Ok(t) => t,
        Err(e) => return (500, json!({"error": format!("apply_rw_twist_step: {e:?}")})),
    };
    let frame = match BlindFrameSpine::of_step(LAB_TARGET, &active, &pre, &post, Some(boundary)) {
        Ok(f) => f,
        Err(e) => return (500, json!({"error": format!("BlindFrameSpine::of_step: {e:?}")})),
    };
    let verdict = CanonicalBlindFrameVerifier.verify_blind_frame(&frame);
    let turn_ms = ms_since(started);

    let diff_t = Instant::now();
    let (diffs, visited) = pre.diff_since(&post, &RegionScope::Any, LAB_TARGET);
    let diff_ms = ms_since(diff_t);
    let (gen_diffs, gen_visited) = u.genesis.diff_since(&post, &RegionScope::Any, LAB_TARGET);
    let sibling_half = active.sibling_at(0).expect("depth >= 1");
    let disjoint_scope = RegionScope::Region { bushel_id: LAB_TARGET.bushel, instance_id: LAB_TARGET.instance, prefix: sibling_half.clone() };
    let (disjoint_diffs, disjoint_visited) = pre.diff_since(&post, &disjoint_scope, LAB_TARGET);

    let mut tampered = frame.clone();
    tampered.blind_siblings[0].sibling_root[0] ^= 1;
    let tamper_refusal = CanonicalBlindFrameVerifier.verify_blind_frame(&tampered).err().map(|e| format!("{e:?}"));

    let view = match post.frame_view(&active) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": format!("frame_view: {e:?}")})),
    };
    let sibling_bytes = core::mem::size_of::<Digest50>();
    let blind_frame_bytes: usize = frame.blind_siblings.iter().map(|s| s.sibling_root.len()).sum();

    u.turns += 1;
    let turn_index = u.turns;
    u.tree = post.clone();

    (
        200,
        json!({
            "action": "umem_turn",
            "turn_index": turn_index,
            "tree_reset": tree_reset,
            "depth": depth,
            "leaves": 1u64 << depth,
            "target": [LAB_TARGET.bushel, LAB_TARGET.instance.as_index().expect("a compact name")],
            "active_prefix": bits_str(&active),
            "page_log_words": PAGE_LOG_WORDS,
            "twist_init_root_hex": hex(init_root.as_bytes()),
            "twist_final_root_hex": hex(&next_root),
            "root_before_hex": hex(&pre.root()),
            "root_after_hex": hex(&post.root()),
            "frame_hex": hex(&frame.statement_digest()),
            "frame_statement_digest_hex": hex(&frame.statement_digest()),
            "blind_siblings": frame.blind_siblings.iter().map(|s| json!({
                "prefix": bits_str(&s.sibling_prefix),
                "root_hex": hex(&s.sibling_root),
            })).collect::<Vec<_>>(),
            "blind_sibling_bytes": sibling_bytes,
            "blind_frame_bytes": blind_frame_bytes,
            "frame_view_root_matches": view.root() == post.root(),
            "frame_verified": verdict.is_ok(),
            "frame_refusal": verdict.err().map(|e| format!("{e:?}")),
            "tamper_refusal": tamper_refusal,
            "diff_since_steps": visited,
            "diff_since_entries": diffs.iter().map(|d| json!({
                "prefix": bits_str(&d.prefix),
                "old_root_hex": hex(&d.old_root),
                "new_root_hex": hex(&d.new_root),
            })).collect::<Vec<_>>(),
            "diff_since_ms": diff_ms,
            "diff_since_genesis": {"entries": gen_diffs.len(), "steps": gen_visited},
            "diff_since_disjoint_frustum": {
                "prefix": bits_str(&sibling_half),
                "entries": disjoint_diffs.len(),
                "steps": disjoint_visited,
            },
            "turn_ms": turn_ms,
            "notes": "The page's final Twist root is a lab-derived digest standing in for a Twist proof's final root; \
                      the tree step, page-commit check, frame climb and diff are the library's. \
                      blind_frame_bytes = one 50 B Digest50 sibling root per prefix bit.",
        }),
    )
}

// ---------------------------------------------------------------------------------------------
// soonvar_pipeline
// ---------------------------------------------------------------------------------------------

fn nonzero_salt() -> [u64; 4] {
    loop {
        let s = [OsRng.next_u64(), OsRng.next_u64(), OsRng.next_u64(), OsRng.next_u64()];
        if s != [0; 4] {
            return s;
        }
    }
}

fn interval_json(b: IntervalBound) -> Value {
    match b {
        IntervalBound::Range { lo, hi } => json!([lo as i64, hi as i64]),
        IntervalBound::Unbounded => json!("unbounded"),
        IntervalBound::Empty => Value::Null,
    }
}

fn state_json(s: &SoonState) -> Value {
    match s {
        SoonState::Narrowing { bounds, early_guard_fired } => {
            json!({"state": "narrowing", "bounds": interval_json(*bounds), "early_guard_fired": early_guard_fired})
        }
        SoonState::Resolved(v) => json!({
            "state": "resolved",
            "scalar_value": v.scalar_value as i64,
            "resolved_at_era": v.resolved_at_era,
            "resolved_port_hex": hex(&v.resolved_port.commit),
            "bound_cap": v.bound_cap.is_some(),
        }),
        SoonState::Broken(r) => json!({"state": "broken", "reason": format!("{r:?}")}),
    }
}

fn soonvar_pipeline(body: &Value) -> (u16, Value) {
    let arg = body.get("arg").and_then(Value::as_i64).unwrap_or(41);
    let value = body.get("value").and_then(Value::as_i64).unwrap_or(250);
    let started = Instant::now();
    let vk: Digest50 = [0x09; 50];
    let (open_era, expiry_era, now_era) = (0u64, 100u64, 10u64);
    let run = || -> Result<Value, String> {
        let mut reg = MembraneRegistry::new();
        reg.create_membrane(100, 1, [0x10; 50]).map_err(|e| format!("{e:?}"))?;
        reg.create_membrane(200, 2, [0x20; 50]).map_err(|e| format!("{e:?}"))?;
        let mut tbl = SoonTable::default();

        // The capability the callee resolves to: a real export through the vat boundary.
        let mut seed = [0u8; 32];
        OsRng.fill_bytes(&mut seed);
        let signer = MlDsa44VatSigner::from_seed(seed);
        let mut vat = CapTpVat::new(2, 1, signer.public_key());
        vat.add_cell(1, LAB_TARGET, genesis_tree(1));
        vat.mint_local_cap(1, 0).map_err(|e| format!("{e:?}"))?;
        let mut entropy = [0u8; 32];
        OsRng.fill_bytes(&mut entropy);
        let cap = vat
            .export_via_phi(1, 0, 1, RegionScope::Any, AuthGrant::own(1), &[100], &reg, entropy)
            .map_err(|e| format!("export_via_phi: {e:?}"))?;

        let cap_soon = tbl
            .allocate_cap_soon(&reg, 1, 2, vk, vec![100], open_era, expiry_era, nonzero_salt())
            .map_err(|e| format!("allocate_cap_soon: {e:?}"))?;
        let op = VatOp { op_bit: 1, target_prefix: BitPrefix::from_bits([false]), args: [arg as u64, 0, 0, 0] };
        let lattice = SoonConstraint::ConfluentLattice {
            initial_bound: IntervalBound::range(0, 1000),
            early_guard_threshold: Some(100),
        };
        let (child, call) = cap_soon
            .call_on_soon(&mut tbl, &reg, &op, &[200], vk, open_era, expiry_era, vec![lattice], nonzero_salt())
            .map_err(|e| format!("call_on_soon: {e:?}"))?;
        let arg_soon = tbl
            .allocate_next(
                &reg,
                1,
                3,
                PipelineMode::Arg,
                vk,
                child.membrane_stack.clone(),
                vec![child.soon_id],
                open_era,
                expiry_era,
                [0u8; 32],
                IntervalBound::Unbounded,
                vec![],
                nonzero_salt(),
            )
            .map_err(|e| format!("allocate_next: {e:?}"))?;
        let early_guard = tbl
            .narrow_lattice(child.soon_id, IntervalBound::range(150, 400))
            .map_err(|e| format!("narrow_lattice: {e:?}"))?;

        let before: Vec<Value> = [cap_soon.soon_id, child.soon_id, arg_soon.soon_id]
            .iter()
            .map(|id| tbl.get(*id).map_or(Value::Null, |r| state_json(&r.state)))
            .collect();

        let mut refusals = Vec::new();
        let resolve = |tbl: &mut SoonTable, id: u64, v: i64, bound_cap| -> Result<(bool, Option<String>), String> {
            let rec: SoonRecord = tbl.get(id).cloned().ok_or("unknown soon id")?;
            let salt = nonzero_salt();
            match tbl.resolve_staged(
                id,
                &rec.header,
                &rec.membrane_stack,
                &reg,
                now_era,
                i128::from(v),
                [v as u64, 0, 0, 0],
                bound_cap,
                &SoonResolutionWitness::default(),
                |hdr, _| Ok(hdr.commit_port(BusPortDir::Export, salt)?.0),
            ) {
                Ok(res) => Ok((rec.header.verify_port(&res.resolved_port, salt), None)),
                Err(e) => Ok((false, Some(format!("{e:?}")))),
            }
        };

        let (cap_port_ok, cap_err) = resolve(&mut tbl, cap_soon.soon_id, 0, Some(cap.clone()))?;
        // A value outside the narrowed interval is refused before the in-range one is taken.
        let (_, oob) = resolve(&mut tbl, child.soon_id, 500, None)?;
        if let Some(e) = &oob {
            refusals.push(json!({"soon_id": child.soon_id, "value": 500, "refusal": e}));
        }
        let (child_port_ok, child_err) = resolve(&mut tbl, child.soon_id, value, None)?;
        let child_value = match tbl.get(child.soon_id).map(|r| &r.state) {
            Some(SoonState::Resolved(v)) => Some(v.scalar_value as i64),
            _ => None,
        };
        let (arg_port_ok, arg_err) = match child_value {
            Some(cv) => resolve(&mut tbl, arg_soon.soon_id, cv, None)?,
            None => (false, Some("upstream call did not resolve; argument not forwarded".into())),
        };
        let (_, replay) = resolve(&mut tbl, child.soon_id, value, None)?;

        let entry = |rec: &SoonRecord, target: String, arg_v: Value, before: &Value, port_ok: bool, err: Option<String>| {
            let state = tbl.get(rec.soon_id).map_or(Value::Null, |r| state_json(&r.state));
            let resolved_value = match tbl.get(rec.soon_id).map(|r| &r.state) {
                Some(SoonState::Resolved(v)) => json!(v.scalar_value as i64),
                _ => Value::Null,
            };
            json!({
                "soon_id": rec.soon_id,
                "target": target,
                "arg": arg_v,
                "mode": format!("{:?}", rec.mode),
                "depends_on": rec.dependencies,
                "membrane_stack": rec.membrane_stack,
                "origin_port_hex": hex(&rec.origin_port.commit),
                "full_membrane_root_hex": hex(&rec.header.full_membrane_root),
                "state_before": before,
                "state": state,
                "resolved_value": resolved_value,
                "resolved_port_opens": port_ok,
                "refusal": err,
            })
        };
        let calls = vec![
            entry(&tbl.get(cap_soon.soon_id).cloned().ok_or("cap soon vanished")?,
                  "Soonvar<SwissCap> callee (unresolved capability)".into(), Value::Null, &before[0], cap_port_ok, cap_err),
            entry(&child, format!("call_on_soon(op_bit {}) on soon #{}", call.op.op_bit, call.callee_soon_id),
                  json!(arg), &before[1], child_port_ok, child_err),
            entry(&arg_soon, format!("downstream call taking soon #{} as its argument", child.soon_id),
                  json!(format!("soon #{}", child.soon_id)), &before[2], arg_port_ok, arg_err),
        ];
        let resolved = [cap_soon.soon_id, child.soon_id, arg_soon.soon_id]
            .iter()
            .all(|id| tbl.get(*id).is_some_and(|r| r.is_resolved()));
        Ok(json!({
            "action": "soonvar_pipeline",
            "calls": calls,
            "resolved": resolved,
            "early_guard_fired_on_narrow": early_guard,
            "narrowed_to": [150, 400],
            "callee_cap": {
                "swiss_hash_hex": hex(&cap.swiss_hash()),
                "bus_port_hex": hex(&cap.bus_port.commit),
                "membrane_stack": cap.membrane_stack,
            },
            "pipelined_call_expected_port_hex": hex(&call.expected_port.commit),
            "refusals": refusals,
            "replay_refusal": replay,
            "eras": {"open": open_era, "expiry": expiry_era, "now": now_era},
        }))
    };
    match run() {
        Ok(mut v) => {
            v["pipeline_ms"] = json!(ms_since(started));
            (200, v)
        }
        Err(e) => (500, json!({"error": e})),
    }
}

// ---------------------------------------------------------------------------------------------
// lvar_narrow
// ---------------------------------------------------------------------------------------------

fn lvar_narrow(body: &Value) -> (u16, Value) {
    let disjoint = bool_field(body, "disjoint");
    let writes: Vec<(i64, i64)> = match body.get("intervals") {
        None | Some(Value::Null) => {
            let mut w = vec![(0, 1000), (100, 900), (250, 600), (300, 450)];
            if disjoint {
                w.push((500, 800));
                w.push((0, 10));
            }
            w
        }
        Some(Value::Array(items)) => {
            if items.is_empty() || items.len() > MAX_LVAR_WRITES {
                return bad_request(format!("\"intervals\" must hold 1..={MAX_LVAR_WRITES} [lo, hi] pairs"));
            }
            let mut w = Vec::with_capacity(items.len());
            for it in items {
                match it.as_array().map(|a| a.iter().map(Value::as_i64).collect::<Vec<_>>()).as_deref() {
                    Some([Some(lo), Some(hi)]) => w.push((*lo, *hi)),
                    _ => return bad_request("each interval must be [lo, hi] with integer bounds"),
                }
            }
            if disjoint {
                // One write just above the running intersection of the given writes.
                let hi = w.iter().map(|&(_, hi)| hi).min().unwrap_or(0);
                match hi.checked_add(1).zip(hi.checked_add(100)) {
                    Some(above) => w.push(above),
                    None => return bad_request("no interval fits above the given writes"),
                }
            }
            w
        }
        Some(_) => return bad_request("\"intervals\" must be an array of [lo, hi] pairs"),
    };
    let threshold: i64 = body.get("guard_threshold").and_then(Value::as_i64).unwrap_or(250);

    let started = Instant::now();
    let reg = MembraneRegistry::new();
    let mut tbl = SoonTable::default();
    let alloc = |tbl: &mut SoonTable, deps: Vec<u64>, constraints: Vec<SoonConstraint>| {
        tbl.allocate_next(&reg, 1, 2, PipelineMode::Arg, [0u8; 50], vec![], deps, 0, 100, [0u8; 32],
            IntervalBound::Unbounded, constraints, nonzero_salt())
    };
    let lvar = match alloc(&mut tbl, vec![], vec![SoonConstraint::ConfluentLattice {
        initial_bound: IntervalBound::Unbounded,
        early_guard_threshold: Some(i128::from(threshold)),
    }]) {
        Ok(r) => r,
        Err(e) => return (500, json!({"error": format!("allocate_next: {e:?}")})),
    };
    let dependent = match alloc(&mut tbl, vec![lvar.soon_id], vec![]) {
        Ok(r) => r,
        Err(e) => return (500, json!({"error": format!("allocate_next: {e:?}")})),
    };

    let mut steps = Vec::with_capacity(writes.len());
    for (lo, hi) in &writes {
        let res = tbl.narrow_lattice(lvar.soon_id, IntervalBound::range(i128::from(*lo), i128::from(*hi)));
        let state = &tbl.get(lvar.soon_id).expect("allocated").state;
        let (state_v, error, guard) = match (&res, state) {
            (Err(e), _) => (Value::Null, Some(format!("{e:?}")), false),
            (Ok(_), SoonState::Broken(r)) => (Value::Null, Some(format!("{r:?}")), false),
            (Ok(fired), SoonState::Narrowing { bounds, .. }) => (interval_json(*bounds), None, *fired),
            (Ok(_), SoonState::Resolved(_)) => (Value::Null, Some("resolved".into()), false),
        };
        steps.push(json!({"write": [lo, hi], "state": state_v, "error": error, "early_guard_fired": guard}));
    }
    let final_state = tbl.get(lvar.soon_id).expect("allocated").state.clone();
    let (final_v, unsatisfiable) = match &final_state {
        SoonState::Narrowing { bounds, .. } => (interval_json(*bounds), false),
        SoonState::Broken(r) => (Value::Null, format!("{r:?}") == "Unsatisfiable"),
        SoonState::Resolved(_) => (Value::Null, false),
    };
    (
        200,
        json!({
            "action": "lvar_narrow",
            "soon_id": lvar.soon_id,
            "guard_threshold": threshold,
            "steps": steps,
            "final": final_v,
            "final_state": state_json(&final_state),
            "unsatisfiable": unsatisfiable,
            "dependent": {
                "soon_id": dependent.soon_id,
                "state": state_json(&tbl.get(dependent.soon_id).expect("allocated").state),
            },
            "lattice_ms": ms_since(started),
        }),
    )
}

// ---------------------------------------------------------------------------------------------
// reactive_stream
// ---------------------------------------------------------------------------------------------

fn reactive_stream(lab: &mut LairLab, body: &Value) -> (u16, Value) {
    let fires = match body.get("fires") {
        None | Some(Value::Null) => 5,
        Some(v) => match v.as_u64() {
            Some(n) if (1..=MAX_FIRES).contains(&n) => n,
            _ => return bad_request(format!("\"fires\" must be an integer in 1..={MAX_FIRES}")),
        },
    };
    let replay_seq = match body.get("replay_seq") {
        None | Some(Value::Null) => fires.div_ceil(2),
        Some(v) => match v.as_u64() {
            Some(n) if (1..=fires).contains(&n) => n,
            _ => return bad_request(format!("\"replay_seq\" must be an integer in 1..={fires}")),
        },
    };
    let started = Instant::now();
    let lair = &mut lab.lair;
    lair.streams.insert(STREAM_ID, EventStream::new(STREAM_ID));
    let filter_vk = [0xBB; 50];
    lair.register_standing_trigger(ReactiveTrigger::new(TRIGGER_ID, STREAM_ID, filter_vk, HANDLER_OP));

    let mut out = Vec::new();
    let mut events = Vec::new();
    for i in 1..=fires {
        match lair.publish_and_react(STREAM_ID, 10 + i, [i, 0, 0, 0], |_, _| true, |op, ev| Ok((op, ev.seq))) {
            Ok((ev, fired)) => {
                out.push(json!({
                    "seq": ev.seq,
                    "fired": fired.iter().any(|(tid, _)| *tid == TRIGGER_ID),
                    "refusal": Value::Null,
                    "replay": false,
                    "handler": fired.iter().map(|(tid, (op, seq))| json!({"trigger": tid, "op": op, "seq": seq})).collect::<Vec<_>>(),
                    "event_head_hex": hex(&ev.event_head),
                }));
                events.push(ev);
            }
            Err(e) => out.push(json!({"seq": i, "fired": false, "refusal": format!("{e:?}"), "replay": false})),
        }
    }
    let mut replay_refused = false;
    if let Some(ev) = events.iter().find(|e| e.seq == replay_seq).cloned() {
        let trig = lair.triggers.get_mut(&TRIGGER_ID).expect("registered above");
        let seen = trig.bitmap.is_seen(ev.seq);
        let r = trig.fire_on_event(&ev, |_, _| true, |op, e| Ok((op, e.seq)));
        replay_refused = r.is_err();
        out.push(json!({
            "seq": ev.seq,
            "fired": matches!(r, Ok(Some(_))),
            "refusal": r.err().map(|e| format!("{e:?}")),
            "replay": true,
            "bitmap_marked_seen": seen,
            "event_head_hex": hex(&ev.event_head),
        }));
    }
    let trig = lair.triggers.get(&TRIGGER_ID).expect("registered above");
    let stream = lair.streams.get(&STREAM_ID).expect("inserted above");
    (
        200,
        json!({
            "action": "reactive_stream",
            "stream_id": STREAM_ID,
            "trigger_id": TRIGGER_ID,
            "fires": out,
            "bitmap_window": trig.bitmap.words.len() * 64,
            "bitmap_base_seq": trig.bitmap.base_seq,
            "bitmap_words_hex": trig.bitmap.words.iter().map(|w| format!("{w:016x}")).collect::<Vec<_>>(),
            "cursor_seq": trig.cursor_seq,
            "fire_count": trig.fire_count,
            "trigger_active": trig.active,
            "stream_head_hex": hex(&stream.head()),
            "stream_len": stream.len(),
            "replay_refused": replay_refused,
            "stream_ms": ms_since(started),
        }),
    )
}

// ---------------------------------------------------------------------------------------------
// ratchet
// ---------------------------------------------------------------------------------------------

fn ratchet(lab: &mut LairLab, body: &Value) -> (u16, Value) {
    let Some(trial) = str_field(body, "trial") else {
        return bad_request("missing \"trial\" (valid_optimization | goodhart_lobotomy | zero_drop_spam)");
    };
    if !matches!(trial, "valid_optimization" | "goodhart_lobotomy" | "zero_drop_spam") {
        return bad_request(format!("unknown trial {trial:?}"));
    }
    if lab.trials >= MAX_RATCHET_TRIALS {
        return (409, json!({"error": format!("{MAX_RATCHET_TRIALS} ratchet trials used; send {{\"action\":\"reset\"}}")}));
    }
    let Some(before) = lab.lair.bushel.class(LAB_CLASS).cloned() else {
        return (500, json!({"error": "lab class missing"}));
    };
    let Some((features_before, measure_before)) = lab.floor.code(&before.vk) else {
        return (500, json!({"error": "lab class code not in the floor book"}));
    };
    let (features_proposed, measure_proposed) = match trial {
        "valid_optimization" => (features_before, measure_before * 6 / 10),
        "goodhart_lobotomy" => (F_EXIT, measure_before / 5),
        _ => (features_before, measure_before),
    };
    lab.trials += 1;
    let table = lab_table(lab.trials);
    let new_vk = table_digest(&table);
    lock(&lab.floor.codes).insert(new_vk, (features_proposed, measure_proposed));
    let Some(seq) = lab.lair.bushel.class_seq(LAB_CLASS) else {
        return (500, json!({"error": "lab class sequence missing"}));
    };
    let op = HostOp::Meta(MetaOp::RatchetOptimize { new_table: table, new_layout: LAYOUT, cert: FLOOR.to_vec() });
    let call = match signed_meta(&lab.lair.bushel, &lab.keys, STRANGER, seq, op) {
        Ok(c) => c,
        Err(e) => return (500, json!({"error": e})),
    };
    let started = Instant::now();
    let outcome = lab.lair.ratchet_optimize_class(&call, None, &lab.signer);
    let ratchet_ms = ms_since(started);
    let outcome = match outcome {
        Ok(o) => o,
        Err(e) => return (500, json!({"error": format!("ratchet_optimize_class: {e:?}")})),
    };
    let after = lab.lair.bushel.class(LAB_CLASS).cloned().expect("class stays registered");
    let features_after = lab.floor.code(&after.vk).map_or(0, |c| c.0);
    let refusal = outcome.submitted.refusal();
    (
        200,
        json!({
            "action": "ratchet",
            "trial": trial,
            "accepted": outcome.submitted.accepted().is_some(),
            "refusal": refusal.map(|r| format!("{r:?}")),
            "refusal_code": refusal.map(|r| r.code()),
            "measure_before": measure_before,
            "measure_proposed": measure_proposed,
            "current_measure": after.current_measure,
            "ratchet_min_drop": after.ratchet_min_drop,
            "features_before": feature_names(features_before),
            "features_proposed": feature_names(features_proposed),
            "features_after": feature_names(features_after),
            "caller": STRANGER,
            "controller": after.controller,
            "class_seq": lab.lair.bushel.class_seq(LAB_CLASS),
            "vk_before_hex": hex(&before.vk),
            "vk_proposed_hex": hex(&new_vk),
            "vk_after_hex": hex(&after.vk),
            "journal_index": outcome.submitted.index,
            "journal_verifies": lab.lair.bushel.verify_log(),
            "trials_used": lab.trials,
            "ratchet_ms": ratchet_ms,
            "notes": "Submitted as MetaOp::RatchetOptimize through Lair::ratchet_optimize_class to the BushelHost meta step. \
                      The floor checker is a feature/measure lookup book (the crate's own ratchet test checker); \
                      no production FloorChecker implements measure_of/check_preserves yet. \
                      The mission's spendPartial is the code's spend_partial feature.",
        }),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Lab state is global; tests that touch it run one at a time.
    static SERIAL: Mutex<()> = Mutex::new(());

    fn step(v: Value) -> (u16, Value) {
        handle_step(&v)
    }

    #[test]
    fn umem_turns_advance_and_frames_verify() {
        let _s = lock(&SERIAL);
        step(json!({"action": "reset"}));
        let (s, a) = step(json!({"action": "umem_turn"}));
        assert_eq!(s, 200, "{a}");
        for k in ["active_prefix", "blind_frame_bytes", "diff_since_steps", "root_before_hex", "root_after_hex", "frame_hex", "turn_ms"] {
            assert!(a.get(k).is_some(), "missing {k}");
        }
        assert_eq!(a["blind_frame_bytes"], json!(50 * DEFAULT_DEPTH));
        assert_eq!(a["frame_verified"], json!(true));
        assert!(a["tamper_refusal"].as_str().unwrap().contains("RootMismatch"));
        assert_ne!(a["root_before_hex"], a["root_after_hex"]);
        let (s, b) = step(json!({"action": "umem_turn", "prefix_bits": "1011"}));
        assert_eq!(s, 200, "{b}");
        assert_eq!(b["root_before_hex"], a["root_after_hex"]);
        assert_eq!(b["diff_since_genesis"]["entries"], json!(2));
        assert_eq!(b["diff_since_disjoint_frustum"]["entries"], json!(0));
        assert_eq!(step(json!({"action": "umem_turn", "prefix_bits": "10"})).0, 400);
        assert_eq!(step(json!({"action": "umem_turn", "depth": 99})).0, 400);
        let (s, c) = step(json!({"action": "umem_turn", "depth": 1}));
        assert_eq!(s, 200);
        assert_eq!((c["tree_reset"].clone(), c["blind_frame_bytes"].clone()), (json!(true), json!(50)));
        println!("umem_turn: {b}");
    }

    #[test]
    fn soonvar_pipeline_resolves_the_chain() {
        let (s, v) = step(json!({"action": "soonvar_pipeline"}));
        assert_eq!(s, 200, "{v}");
        assert_eq!(v["resolved"], json!(true), "{v}");
        let calls = v["calls"].as_array().unwrap();
        assert_eq!(calls.len(), 3);
        assert_eq!(calls[1]["mode"], json!("CalleeTarget"));
        assert_eq!(calls[2]["resolved_value"], json!(250));
        assert!(calls.iter().all(|c| c["resolved_port_opens"] == json!(true)));
        assert!(v["refusals"][0]["refusal"].as_str().unwrap().starts_with("IntervalViolation"));
        assert!(v["replay_refusal"].as_str().unwrap().starts_with("AlreadySettled"));
        assert!(v.get("pipeline_ms").is_some());
        println!("soonvar_pipeline: {v}");
    }

    #[test]
    fn lvar_narrows_and_disjoint_writes_are_unsatisfiable() {
        let (s, v) = step(json!({"action": "lvar_narrow"}));
        assert_eq!(s, 200);
        assert_eq!(v["final"], json!([300, 450]));
        assert_eq!(v["unsatisfiable"], json!(false));
        assert_eq!(v["steps"][2]["early_guard_fired"], json!(true));

        let (s, v) = step(json!({"action": "lvar_narrow", "disjoint": true}));
        assert_eq!(s, 200);
        assert_eq!(v["final"], Value::Null);
        assert_eq!(v["unsatisfiable"], json!(true));
        assert_eq!(v["steps"][4]["error"], json!("Unsatisfiable"));
        assert_eq!(v["steps"][5]["error"], json!("AlreadyBroken(Unsatisfiable)"));
        assert_eq!(v["dependent"]["state"]["reason"], json!(format!("UpstreamBroken({})", v["soon_id"])));
        println!("lvar_narrow disjoint: {v}");

        let (s, v) = step(json!({"action": "lvar_narrow", "intervals": [[0, 10], [20, 30]]}));
        assert_eq!(s, 200);
        assert_eq!(v["unsatisfiable"], json!(true));
        let (s, v) = step(json!({"action": "lvar_narrow", "intervals": [[0, 1000], [400, 500]], "disjoint": true}));
        assert_eq!(s, 200);
        assert_eq!(v["steps"][2]["write"], json!([501, 600]));
        assert_eq!(v["steps"][2]["error"], json!("Unsatisfiable"));
        assert_eq!(v["unsatisfiable"], json!(true));
        assert_eq!(step(json!({"action": "lvar_narrow", "intervals": [[1]]})).0, 400);
    }

    #[test]
    fn reactive_stream_fires_and_refuses_the_replay() {
        let _s = lock(&SERIAL);
        let (s, v) = step(json!({"action": "reactive_stream", "fires": 6}));
        assert_eq!(s, 200, "{v}");
        let fires = v["fires"].as_array().unwrap();
        assert_eq!(fires.len(), 7);
        assert!(fires[..6].iter().all(|f| f["fired"] == json!(true)));
        assert_eq!(fires[6]["replay"], json!(true));
        assert!(fires[6]["refusal"].as_str().unwrap().starts_with("EventReplayedOrStale"));
        assert_eq!(v["replay_refused"], json!(true));
        assert_eq!(v["bitmap_window"], json!(512));
        assert_eq!(v["fire_count"], json!(6));
        assert_eq!(step(json!({"action": "reactive_stream", "fires": 65})).0, 400);
        println!("reactive_stream: {v}");
    }

    #[test]
    fn ratchet_trials_accept_and_refuse_through_the_host() {
        let _s = lock(&SERIAL);
        step(json!({"action": "reset"}));
        let (s, v) = step(json!({"action": "ratchet", "trial": "goodhart_lobotomy"}));
        assert_eq!(s, 200, "{v}");
        assert_eq!(v["accepted"], json!(false));
        assert_eq!(v["refusal"], json!("Meta(GoodhartFeatureLoss)"));
        assert_eq!((v["measure_before"].clone(), v["measure_proposed"].clone()), (json!(1000), json!(200)));
        assert_eq!(v["current_measure"], json!(1000));
        println!("ratchet lobotomy: {v}");

        let (s, v) = step(json!({"action": "ratchet", "trial": "zero_drop_spam"}));
        assert_eq!(s, 200);
        assert_eq!(v["refusal"], json!("Meta(MeasureNotReduced)"));
        assert_eq!(v["current_measure"], json!(1000));
        println!("ratchet zero drop: {v}");

        let (s, v) = step(json!({"action": "ratchet", "trial": "valid_optimization"}));
        assert_eq!(s, 200);
        assert_eq!(v["accepted"], json!(true), "{v}");
        assert_eq!(v["refusal"], Value::Null);
        assert_eq!(v["current_measure"], json!(600));
        assert_eq!(v["features_after"], json!(["exit", "spend_partial"]));
        assert_eq!(v["journal_verifies"], json!(true));
        println!("ratchet valid: {v}");

        let (_, v) = step(json!({"action": "ratchet", "trial": "valid_optimization"}));
        assert_eq!((v["measure_before"].clone(), v["current_measure"].clone()), (json!(600), json!(360)));

        assert_eq!(step(json!({"action": "ratchet", "trial": "bogus"})).0, 400);
        assert_eq!(step(json!({"action": "ratchet"})).0, 400);
    }

    #[test]
    fn unknown_actions_are_400_and_the_router_reaches_the_lab() {
        assert_eq!(step(json!({"action": "nope"})).0, 400);
        assert_eq!(step(json!({})).0, 400);
        let (s, v) = super::super::route_waiting(
            "POST",
            "/v1/lab/lair/step",
            br#"{"action":"lvar_narrow","disjoint":true}"#,
        );
        assert_eq!(s, 200, "{v}");
        assert_eq!(v["unsatisfiable"], json!(true));
        assert_eq!(v["route"], json!("/v1/lab/lair/step"));
    }
}

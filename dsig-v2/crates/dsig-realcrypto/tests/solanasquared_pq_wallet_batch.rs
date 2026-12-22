//! The post-quantum smart wallet of `PanZk.Bushel.PqSmartWallet`
//! (`panzk/lean/PanZk/Bushel/PqSmartWallet.lean`) run with real FIPS 204 ML-DSA-65 device keys.
//!
//! Devices sign with the RustCrypto `ml-dsa` crate (deterministic ML-DSA.Sign, standing in for
//! a phone's or laptop's secure element); every signature is checked by this crate's own
//! `mldsa65::verify`, the verifier the `mldsa65_residue` circuit proves. Guardians are
//! Construction A of `pqtr-sched`: each commits a Keccak-256 tree of per-event leaves in
//! `pqtr_sched::slot_leaf`'s format, and a release is the 64-byte seed of one leaf with its path,
//! checked as `pqtr_sched::Release::verify` checks it.
//!
//! `step` below is the Lean `step` transcribed for the test (the Lean model is the
//! specification; the message encoding is pinned to it by `sampleMsg_encoding`). The tests run
//! the wallet's whole life: quorum spends, decoded `Approve` charging against the window cap,
//! delegate pulls, vouchers revoked by a freeze, a recovery request refused before its event,
//! cancelled by the devices, and finished after two devices are lost. The last test measures
//! the authorization bytes a stripped batch does not carry and proves one device signature in
//! the residue circuit.

use std::time::Instant;

use dsig_field::keccak::keccak256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mldsa65::{self, PK_BYTES, SIG_BYTES, format_message, verify_trace};
use dsig_realcrypto::mldsa65_circuit::{Choices, MlDsaCircuit, Statement};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

/// `walletCtx`: the FIPS 204 context string of every wallet signature.
const CTX: &[u8] = b"dregg/pq-wallet/v1";
/// Solana legacy and v1 transaction limits.
const LEGACY_PACKET: usize = 1232;
const V1_PACKET: usize = 4096;

fn keccak(parts: &[&[u8]]) -> [u8; 32] {
    keccak256(&parts.concat())
}

// ---------------------------------------------------------------------------------------------
// The signed message (`AuthMsg`, `encodeAuth`).
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AuthMsg {
    op: u8,
    wallet_id: [u8; 32],
    nonce: u64,
    freeze_epoch: u64,
    keyset_epoch: u64,
    policy_digest: [u8; 32],
    call_digest: [u8; 32],
}

/// `encodeAuth`: 121 bytes, every field little-endian.
fn encode_auth(m: &AuthMsg) -> [u8; 121] {
    let mut out = [0u8; 121];
    out[0] = m.op;
    out[1..33].copy_from_slice(&m.wallet_id);
    out[33..41].copy_from_slice(&m.nonce.to_le_bytes());
    out[41..49].copy_from_slice(&m.freeze_epoch.to_le_bytes());
    out[49..57].copy_from_slice(&m.keyset_epoch.to_le_bytes());
    out[57..89].copy_from_slice(&m.policy_digest);
    out[89..121].copy_from_slice(&m.call_digest);
    out
}

/// A number as the 32 little-endian bytes `le 32` writes.
fn le32(x: u64) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[..8].copy_from_slice(&x.to_le_bytes());
    out
}

// ---------------------------------------------------------------------------------------------
// Devices.
// ---------------------------------------------------------------------------------------------

struct Device {
    sk: ExpandedSigningKey<MlDsa65>,
    pk: Vec<u8>,
}

impl Device {
    fn new(i: u8) -> Device {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([i; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        assert_eq!(pk.len(), PK_BYTES);
        Device { sk, pk }
    }

    fn sign(&self, msg: &[u8]) -> Vec<u8> {
        let sig = self.sk.sign_deterministic(msg, CTX).expect("context fits").encode().as_slice().to_vec();
        assert_eq!(sig.len(), SIG_BYTES);
        sig
    }
}

// ---------------------------------------------------------------------------------------------
// Policy, instructions, account.
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Policy {
    mint: u64,
    cap: u64,
    window: u64,
}

impl Policy {
    fn digest(&self) -> [u8; 32] {
        keccak(&[
            b"dregg/pq-wallet/v1/policy",
            &self.mint.to_le_bytes(),
            &self.cap.to_le_bytes(),
            &self.window.to_le_bytes(),
        ])
    }
}

/// A decoded SPL Token / Token-2022 instruction (`Ix`).
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ix {
    Transfer { mint: u64, amount: u64 },
    Approve { mint: u64, delegate: [u8; 32], amount: u64 },
    Revoke { mint: u64 },
    Other { program: [u8; 32], data: Vec<u8> },
}

impl Ix {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Ix::Transfer { mint, amount } => {
                out.push(0);
                out.extend(mint.to_le_bytes());
                out.extend(amount.to_le_bytes());
            }
            Ix::Approve { mint, delegate, amount } => {
                out.push(1);
                out.extend(mint.to_le_bytes());
                out.extend(delegate);
                out.extend(amount.to_le_bytes());
            }
            Ix::Revoke { mint } => {
                out.push(2);
                out.extend(mint.to_le_bytes());
            }
            Ix::Other { program, data } => {
                out.push(3);
                out.extend(program);
                out.extend((data.len() as u32).to_le_bytes());
                out.extend(data);
            }
        }
    }
}

fn encode_ixs(ixs: &[Ix]) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(ixs.len() as u8);
    for ix in ixs {
        ix.encode(&mut out);
    }
    out
}

fn ixs_digest(ixs: &[Ix]) -> [u8; 32] {
    keccak(&[b"dregg/pq-wallet/v1/ixs", &encode_ixs(ixs)])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Acct {
    balance: u64,
    delegate: [u8; 32],
    allowance: u64,
}

/// `applyIx` of `Design.full`: (new charge, new account, outflow).
fn apply_ix(p: &Policy, c: u64, a: &Acct, ix: &Ix) -> Option<(u64, Acct, u64)> {
    match *ix {
        Ix::Transfer { mint, amount } => (mint == p.mint && amount <= a.balance && c + amount <= p.cap)
            .then(|| (c + amount, Acct { balance: a.balance - amount, ..*a }, amount)),
        Ix::Approve { mint, delegate, amount } => {
            let ch = amount.saturating_sub(a.allowance);
            (mint == p.mint && c + ch <= p.cap).then(|| (c + ch, Acct { delegate, allowance: amount, ..*a }, 0))
        }
        Ix::Revoke { mint } => (mint == p.mint).then(|| (c, Acct { allowance: 0, ..*a }, 0)),
        Ix::Other { .. } => None,
    }
}

fn apply_ixs(p: &Policy, mut c: u64, mut a: Acct, ixs: &[Ix]) -> Option<(u64, Acct, u64)> {
    let mut out = 0;
    for ix in ixs {
        let (c2, a2, o) = apply_ix(p, c, &a, ix)?;
        (c, a, out) = (c2, a2, out + o);
    }
    Some((c, a, out))
}

// ---------------------------------------------------------------------------------------------
// Keysets and quorums.
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Keyset {
    devices: Vec<Vec<u8>>,
    k: usize,
    freeze_k: usize,
}

impl Keyset {
    fn of(devices: &[&Device], k: usize, freeze_k: usize) -> Keyset {
        Keyset { devices: devices.iter().map(|d| d.pk.clone()).collect(), k, freeze_k }
    }

    fn well_formed(&self) -> bool {
        1 <= self.k && self.k <= self.devices.len() && 1 <= self.freeze_k && self.freeze_k <= self.devices.len()
    }

    fn digest(&self, p: &Policy) -> [u8; 32] {
        let mut b = Vec::new();
        b.extend((self.k as u32).to_le_bytes());
        b.extend((self.freeze_k as u32).to_le_bytes());
        for pk in &self.devices {
            b.extend(pk);
        }
        keccak(&[b"dregg/pq-wallet/v1/rotate", &b, &p.digest()])
    }
}

/// Device positions with one signature each.
type Approval = Vec<(usize, Vec<u8>)>;

/// `quorum`: at least `need` signatures at distinct positions, each verifying under the key at
/// its position with FIPS 204 ML-DSA-65.
fn quorum(ks: &Keyset, msg: &[u8], need: usize, ap: &Approval) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    need <= ap.len()
        && ap.iter().all(|(i, _)| seen.insert(*i))
        && ap.iter().all(|(i, sig)| ks.devices.get(*i).is_some_and(|pk| mldsa65::verify(pk, msg, CTX, sig)))
}

// ---------------------------------------------------------------------------------------------
// Construction A guardians (`pqtr-sched` leaf and tree format).
// ---------------------------------------------------------------------------------------------

/// `pqtr_sched::Tag::round(Slot { chain_id, epoch, round: lane, outcome: 0 })`, encoded.
fn tag(chain_id: u64, epoch: u64, lane: u64) -> [u8; 41] {
    let mut t = [0u8; 41];
    t[0] = 0; // Kind::OwnChain: a predicate over the home chain's state.
    t[1..13].copy_from_slice(b"pqtr/v1/slot");
    t[13..21].copy_from_slice(&chain_id.to_le_bytes());
    t[21..29].copy_from_slice(&epoch.to_le_bytes());
    t[29..37].copy_from_slice(&lane.to_le_bytes());
    t[37..41].copy_from_slice(&0u32.to_le_bytes());
    t
}

/// `pqtr_sched::slot_leaf`.
fn slot_leaf(member: u32, tag: &[u8; 41], seed_hash: &[u8; 32], key_hash: &[u8; 32]) -> [u8; 32] {
    keccak(&[b"pqtr/v2/slot-leaf", &member.to_le_bytes(), tag, seed_hash, key_hash])
}

fn node(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    keccak(&[b"pqtr/v1/node", a, b])
}

/// `pqtr_core::merkle::Path::verify`.
fn path_verify(root: &[u8; 32], count: u32, index: u32, siblings: &[[u8; 32]], mut h: [u8; 32]) -> bool {
    if index >= count || siblings.len() != (count - 1).checked_ilog2().map_or(0, |k| k + 1) as usize {
        return false;
    }
    let (mut i, mut width) = (index, count);
    for other in siblings {
        if i ^ 1 >= width && *other != h {
            return false;
        }
        h = if i & 1 == 0 { node(&h, other) } else { node(other, &h) };
        i >>= 1;
        width = width.div_ceil(2);
    }
    h == *root
}

/// The guardian's schedule commitment as the wallet stores it (`GuardianRec`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct GuardianRec {
    member: u32,
    chain_id: u64,
    epoch: u64,
    count: u32,
    root: [u8; 32],
}

/// A seed release (`Release`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Release {
    member: u32,
    seed: [u8; 64],
    key_hash: [u8; 32],
    index: u32,
    siblings: Vec<[u8; 32]>,
}

/// `relOk`: the release opens the leaf of `lane` in the guardian's committed tree.
fn rel_ok(g: &GuardianRec, lane: u64, r: &Release) -> bool {
    r.member == g.member
        && r.index as u64 == lane
        && path_verify(
            &g.root,
            g.count,
            r.index,
            &r.siblings,
            slot_leaf(r.member, &tag(g.chain_id, g.epoch, lane), &keccak(&[&r.seed]), &r.key_hash),
        )
}

/// A guardian: a master secret and the tree of its per-lane leaves. It holds nothing of the
/// wallet's.
struct Guardian {
    master: [u8; 32],
    rec: GuardianRec,
    levels: Vec<Vec<[u8; 32]>>,
}

impl Guardian {
    fn seed(master: &[u8; 32], lane: u64) -> [u8; 64] {
        let mut s = [0u8; 64];
        s[..32].copy_from_slice(&keccak(&[b"guardian-seed/0", master, &lane.to_le_bytes()]));
        s[32..].copy_from_slice(&keccak(&[b"guardian-seed/1", master, &lane.to_le_bytes()]));
        s
    }

    fn key_hash(master: &[u8; 32], lane: u64) -> [u8; 32] {
        keccak(&[b"guardian-key", master, &lane.to_le_bytes()])
    }

    fn commit(member: u32, master: [u8; 32], chain_id: u64, epoch: u64, lanes: u32) -> Guardian {
        let leaves: Vec<[u8; 32]> = (0..lanes as u64)
            .map(|l| {
                slot_leaf(
                    member,
                    &tag(chain_id, epoch, l),
                    &keccak(&[&Guardian::seed(&master, l)]),
                    &Guardian::key_hash(&master, l),
                )
            })
            .collect();
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let next = levels.last().unwrap().chunks(2).map(|p| node(&p[0], p.get(1).unwrap_or(&p[0]))).collect();
            levels.push(next);
        }
        let rec = GuardianRec { member, chain_id, epoch, count: lanes, root: levels.last().unwrap()[0] };
        Guardian { master, rec, levels }
    }

    /// The release for `lane`, published once the guardian sees the request's event.
    fn release(&self, lane: u64) -> Release {
        let mut i = lane as usize;
        let siblings = self.levels[..self.levels.len() - 1]
            .iter()
            .map(|level| {
                let h = *level.get(i ^ 1).unwrap_or(&level[i]);
                i >>= 1;
                h
            })
            .collect();
        Release {
            member: self.rec.member,
            seed: Guardian::seed(&self.master, lane),
            key_hash: Guardian::key_hash(&self.master, lane),
            index: lane as u32,
            siblings,
        }
    }
}

/// `Formula`: threshold gates over guardian releases and timelocks.
#[derive(Clone, Debug)]
enum Formula {
    Guardian(usize),
    After(u64),
    Thr(usize, Vec<Formula>),
}

impl Formula {
    fn eval(&self, g: &dyn Fn(usize) -> bool, el: u64) -> bool {
        match self {
            Formula::Guardian(i) => g(*i),
            Formula::After(t) => *t <= el,
            Formula::Thr(k, cs) => *k <= cs.iter().filter(|c| c.eval(g, el)).count(),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The wallet (`Wallet`, `Sys`, `Call`, `step`).
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Request {
    lane: u64,
    new_keyset: Keyset,
    posted_at: u64,
}

/// A poster's place: how many requests it posted, and the one that stands.
#[derive(Clone, Debug, Default)]
struct Slot {
    count: u64,
    request: Option<Request>,
}

#[derive(Clone, Debug)]
struct Wallet {
    wallet_id: [u8; 32],
    keyset: Keyset,
    keyset_epoch: u64,
    nonce: u64,
    freeze_epoch: u64,
    frozen: bool,
    policy: Policy,
    window_start: u64,
    charged: u64,
    spent: Vec<u64>,
    guardians: Vec<GuardianRec>,
    recovery: Formula,
    recovery_delay: u64,
    /// Who may post a recovery request, each in the slot at its place.
    posters: Vec<Vec<u8>>,
    slots: Vec<Slot>,
}

#[derive(Clone, Debug)]
struct Sys {
    w: Wallet,
    acct: Acct,
    clock: u64,
    /// What left the account since the window began.
    outflow: u64,
}

#[derive(Clone, Debug)]
enum Call {
    Exec { ixs: Vec<Ix>, ap: Approval },
    Redeem { vid: u64, ixs: Vec<Ix>, ap: Approval },
    Freeze { ap: Approval },
    Unfreeze { ap: Approval },
    Rotate { ks: Keyset, policy: Policy, ap: Approval },
    CancelRecovery { ap: Approval },
    RollWindow,
    PostRecovery { by: usize, ks: Keyset, sig: Vec<u8> },
    FinishRecovery { slot: usize, rels: Vec<(usize, Release)> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    Quorum,
    Frozen,
    NotFrozen,
    Policy,
    Spent,
    Keyset,
    Allowance,
    NoRequest,
    Poster,
    BeforeEvent,
    Formula,
    Window,
}

fn msg_of(w: &Wallet, op: u8, nonce: u64, cd: [u8; 32]) -> AuthMsg {
    AuthMsg {
        op,
        wallet_id: w.wallet_id,
        nonce,
        freeze_epoch: w.freeze_epoch,
        keyset_epoch: w.keyset_epoch,
        policy_digest: w.policy.digest(),
        call_digest: cd,
    }
}

/// `laneOf` of poster `i`'s next request.
fn next_lane(w: &Wallet, i: usize) -> u64 {
    i as u64 + w.slots.len() as u64 * w.slots[i].count
}

/// `postMsg`: what poster `i` signs to post `ks`.
fn post_msg(w: &Wallet, i: usize, ks: &Keyset) -> [u8; 121] {
    encode_auth(&msg_of(w, 6, next_lane(w, i), ks.digest(&w.policy)))
}

/// `clearSlots`.
fn clear(w: &mut Wallet) {
    w.slots.iter_mut().for_each(|s| s.request = None);
}

impl Call {
    /// `Call.auth`: the signed message, the quorum and the approval.
    fn auth(&self, w: &Wallet) -> Option<(AuthMsg, usize, &Approval)> {
        Some(match self {
            Call::Exec { ixs, ap } => (msg_of(w, 0, w.nonce, ixs_digest(ixs)), w.keyset.k, ap),
            Call::Redeem { vid, ixs, ap } => (msg_of(w, 5, *vid, ixs_digest(ixs)), w.keyset.k, ap),
            Call::Freeze { ap } => (msg_of(w, 1, w.nonce, [0; 32]), w.keyset.freeze_k, ap),
            Call::Unfreeze { ap } => (msg_of(w, 2, w.nonce, [0; 32]), w.keyset.k, ap),
            Call::Rotate { ks, policy, ap } => (msg_of(w, 3, w.nonce, ks.digest(policy)), w.keyset.k, ap),
            Call::CancelRecovery { ap } => (msg_of(w, 4, w.nonce, [0; 32]), w.keyset.k, ap),
            Call::RollWindow | Call::PostRecovery { .. } | Call::FinishRecovery { .. } => return None,
        })
    }

    fn approval_mut(&mut self) -> Option<&mut Approval> {
        match self {
            Call::Exec { ap, .. }
            | Call::Redeem { ap, .. }
            | Call::Freeze { ap }
            | Call::Unfreeze { ap }
            | Call::Rotate { ap, .. }
            | Call::CancelRecovery { ap } => Some(ap),
            _ => None,
        }
    }

    /// The call signed by `signers` (positions in the keyset in force at `w`).
    fn signed(mut self, w: &Wallet, signers: &[(usize, &Device)]) -> Call {
        let (m, _, _) = self.auth(w).expect("a signed call");
        let msg = encode_auth(&m);
        *self.approval_mut().unwrap() = signers.iter().map(|(i, d)| (*i, d.sign(&msg))).collect();
        self
    }
}

fn released(w: &Wallet, lane: u64, rels: &[(usize, Release)], i: usize) -> bool {
    w.guardians.get(i).is_some_and(|g| rels.iter().any(|(j, r)| *j == i && rel_ok(g, lane, r)))
}

/// `step` of `Design.full`.
fn step(s: &Sys, c: &Call) -> Result<Sys, Refusal> {
    if let Some((m, need, ap)) = c.auth(&s.w) {
        if !quorum(&s.w.keyset, &encode_auth(&m), need, ap) {
            return Err(Refusal::Quorum);
        }
    }
    let mut t = s.clone();
    match c {
        Call::Exec { ixs, .. } | Call::Redeem { ixs, .. } => {
            if s.w.frozen {
                return Err(Refusal::Frozen);
            }
            if let Call::Redeem { vid, .. } = c {
                if s.w.spent.contains(vid) {
                    return Err(Refusal::Spent);
                }
                t.w.spent.insert(0, *vid);
            } else {
                t.w.nonce += 1;
            }
            let (c2, a2, o) = apply_ixs(&s.w.policy, s.w.charged, s.acct, ixs).ok_or(Refusal::Policy)?;
            (t.w.charged, t.acct, t.outflow) = (c2, a2, s.outflow + o);
        }
        Call::Freeze { .. } => {
            t.w.nonce += 1;
            t.w.freeze_epoch += 1;
            t.w.frozen = true;
        }
        Call::Unfreeze { .. } => {
            if !s.w.frozen {
                return Err(Refusal::NotFrozen);
            }
            t.w.nonce += 1;
            t.w.frozen = false;
        }
        Call::Rotate { ks, policy, .. } => {
            if !ks.well_formed() {
                return Err(Refusal::Keyset);
            }
            t.w.nonce += 1;
            t.w.keyset = ks.clone();
            t.w.keyset_epoch += 1;
            clear(&mut t.w);
            if *policy != s.w.policy {
                if s.acct.allowance != 0 {
                    return Err(Refusal::Allowance);
                }
                (t.w.policy, t.w.window_start, t.w.charged, t.outflow) = (*policy, s.clock, 0, 0);
            }
        }
        Call::CancelRecovery { .. } => {
            t.w.nonce += 1;
            clear(&mut t.w);
        }
        Call::RollWindow => {
            if s.w.window_start + s.w.policy.window > s.clock {
                return Err(Refusal::Window);
            }
            (t.w.window_start, t.w.charged, t.outflow) = (s.clock, s.acct.allowance, 0);
        }
        Call::PostRecovery { by, ks, sig } => {
            if !s.w.posters.get(*by).is_some_and(|pk| mldsa65::verify(pk, &post_msg(&s.w, *by, ks), CTX, sig)) {
                return Err(Refusal::Poster);
            }
            if !ks.well_formed() {
                return Err(Refusal::Keyset);
            }
            let request = Request { lane: next_lane(&s.w, *by), new_keyset: ks.clone(), posted_at: s.clock };
            t.w.slots[*by] = Slot { count: s.w.slots[*by].count + 1, request: Some(request) };
        }
        Call::FinishRecovery { slot, rels } => {
            let r = s.w.slots.get(*slot).and_then(|x| x.request.as_ref()).ok_or(Refusal::NoRequest)?;
            if r.posted_at + s.w.recovery_delay > s.clock {
                return Err(Refusal::BeforeEvent);
            }
            if !s.w.recovery.eval(&|i| released(&s.w, r.lane, rels, i), s.clock - r.posted_at) {
                return Err(Refusal::Formula);
            }
            t.w.keyset = r.new_keyset.clone();
            t.w.keyset_epoch += 1;
            clear(&mut t.w);
        }
    }
    Ok(t)
}

/// The delegate pulls `x` within its allowance (`Ev.pull`).
fn pull(s: &Sys, x: u64) -> Option<Sys> {
    (x <= s.acct.allowance && x <= s.acct.balance).then(|| {
        let mut t = s.clone();
        t.acct.balance -= x;
        t.acct.allowance -= x;
        t.outflow += x;
        t
    })
}

fn tick(s: &Sys, dt: u64) -> Sys {
    Sys { clock: s.clock + dt, ..s.clone() }
}

/// `Inv`, checked after every transition.
fn inv(s: &Sys) -> bool {
    s.outflow + s.acct.allowance <= s.w.charged && s.w.charged <= s.w.policy.cap
}

const MINT: u64 = 7;
const DAY: u64 = 86_400;
const CHAIN: u64 = 0x50_4c_5351; // the L2's chain id in guardian tags
const DELEGATE: [u8; 32] = [0xde; 32];

fn wallet(devices: &[&Device], guardians: &[&Guardian], posters: &[&Device]) -> Sys {
    Sys {
        w: Wallet {
            wallet_id: le32(0x5157),
            keyset: Keyset::of(devices, 3, 1),
            keyset_epoch: 0,
            nonce: 0,
            freeze_epoch: 0,
            frozen: false,
            policy: Policy { mint: MINT, cap: 1_000, window: DAY },
            window_start: 0,
            charged: 0,
            spent: Vec::new(),
            guardians: guardians.iter().map(|g| g.rec.clone()).collect(),
            // Two of the three guardians, or one guardian once a week has passed.
            recovery: Formula::Thr(
                2,
                vec![Formula::Guardian(0), Formula::Guardian(1), Formula::Guardian(2), Formula::After(7 * DAY)],
            ),
            recovery_delay: 2 * DAY,
            posters: posters.iter().map(|d| d.pk.clone()).collect(),
            slots: vec![Slot::default(); posters.len()],
        },
        acct: Acct { balance: 5_000, delegate: [0; 32], allowance: 0 },
        clock: 0,
        outflow: 0,
    }
}

#[test]
fn encoding_is_the_lean_sample() {
    // `PanZk.Bushel.PqSmartWallet.sampleMsg_encoding`.
    let m = AuthMsg {
        op: 0,
        wallet_id: le32(0x5157),
        nonce: 7,
        freeze_epoch: 2,
        keyset_epoch: 1,
        policy_digest: le32(0xa1),
        call_digest: le32(0xc0ffee),
    };
    let mut want = vec![0u8, 0x57, 0x51];
    want.extend([0; 30]);
    want.extend([7, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0xa1]);
    want.extend([0; 31]);
    want.extend([0xee, 0xff, 0xc0]);
    want.extend([0; 29]);
    assert_eq!(encode_auth(&m).to_vec(), want);
}

#[test]
fn wallet_lifecycle_with_mldsa65_devices_and_guardians() {
    let dev: Vec<Device> = (1..=6).map(Device::new).collect();
    let guardians: Vec<Guardian> =
        (0..3).map(|i| Guardian::commit(101 + i, [0x60 + i as u8; 32], CHAIN, 1, 8)).collect();
    let g: Vec<&Guardian> = guardians.iter().collect();
    // Two of the guardians may post requests, with keys of their own.
    let poster = [Device::new(7), Device::new(8)];
    let mut s = wallet(&[&dev[0], &dev[1], &dev[2], &dev[3]], &g, &[&poster[0], &poster[1]]);
    let post = |w: &Wallet, by: usize, ks: &Keyset| {
        Call::PostRecovery { by, ks: ks.clone(), sig: poster[by].sign(&post_msg(w, by, ks)) }
    };
    let lane_of = |s: &Sys, i: usize| s.w.slots[i].request.as_ref().unwrap().lane;
    assert!(inv(&s));

    // A 3-of-4 spend, signed by devices 0, 2 and 3: the receipt names them.
    let spend = Call::Exec { ixs: vec![Ix::Transfer { mint: MINT, amount: 300 }], ap: vec![] }
        .signed(&s.w, &[(0, &dev[0]), (2, &dev[2]), (3, &dev[3])]);
    let s1 = step(&s, &spend).expect("quorum spend");
    assert_eq!((s1.acct.balance, s1.outflow, s1.w.nonce), (4_700, 300, 1));
    // The same approval again: the nonce has moved, so its signatures are over other bytes.
    assert_eq!(step(&s1, &spend).err(), Some(Refusal::Quorum));
    s = s1;

    // Wrong quorums: two signers; a repeated position; a key outside the keyset; a signature
    // over another call.
    let transfer = |amount| Call::Exec { ixs: vec![Ix::Transfer { mint: MINT, amount }], ap: vec![] };
    let two = transfer(10).signed(&s.w, &[(0, &dev[0]), (1, &dev[1])]);
    assert_eq!(step(&s, &two).err(), Some(Refusal::Quorum));
    let repeated = transfer(10).signed(&s.w, &[(0, &dev[0]), (1, &dev[1]), (1, &dev[1])]);
    assert_eq!(step(&s, &repeated).err(), Some(Refusal::Quorum));
    let outsider = transfer(10).signed(&s.w, &[(0, &dev[0]), (1, &dev[1]), (2, &dev[5])]);
    assert_eq!(step(&s, &outsider).err(), Some(Refusal::Quorum));
    let Call::Exec { ap, .. } = transfer(10).signed(&s.w, &[(0, &dev[0]), (1, &dev[1]), (2, &dev[2])]) else {
        unreachable!()
    };
    let swapped = Call::Exec { ixs: vec![Ix::Transfer { mint: MINT, amount: 4_000 }], ap };
    assert_eq!(step(&s, &swapped).err(), Some(Refusal::Quorum));

    let q = |w: &Wallet, c: Call| c.signed(w, &[(0, &dev[0]), (1, &dev[1]), (2, &dev[2])]);

    // Decoded `Approve`: 300 charged, an allowance of 900 would bring the window to 1,200.
    let big = q(&s.w, Call::Exec { ixs: vec![Ix::Approve { mint: MINT, delegate: DELEGATE, amount: 900 }], ap: vec![] });
    assert_eq!(step(&s, &big).err(), Some(Refusal::Policy));
    // Undecodable instructions are refused whatever their amount.
    let other = q(&s.w, Call::Exec { ixs: vec![Ix::Other { program: [9; 32], data: vec![1, 2, 3] }], ap: vec![] });
    assert_eq!(step(&s, &other).err(), Some(Refusal::Policy));
    let ok = q(&s.w, Call::Exec { ixs: vec![Ix::Approve { mint: MINT, delegate: DELEGATE, amount: 600 }], ap: vec![] });
    s = step(&s, &ok).expect("approve within the cap");
    assert_eq!((s.w.charged, s.acct.allowance), (900, 600));
    assert!(inv(&s));
    // The delegate pulls everything it may; one more unit is not there.
    s = pull(&s, 600).expect("delegate pull");
    assert!(pull(&s, 1).is_none());
    assert_eq!(s.outflow, 900);
    assert!(inv(&s));
    // A further transfer of 101 would pass the cap; 100 fits exactly.
    assert_eq!(step(&s, &q(&s.w, transfer(101))).err(), Some(Refusal::Policy));
    s = step(&s, &q(&s.w, transfer(100))).expect("exactly the cap");
    assert_eq!(s.outflow, 1_000);
    assert!(inv(&s));
    // The window rolls only once it has elapsed; the new window starts from the allowance.
    assert_eq!(step(&s, &Call::RollWindow).err(), Some(Refusal::Window));
    s = step(&tick(&s, DAY), &Call::RollWindow).expect("next window");
    assert_eq!((s.w.charged, s.outflow), (0, 0));

    // A voucher signed now, then a freeze by one device and an unfreeze by the quorum: the
    // voucher's signatures are over the old freeze epoch.
    let voucher = q(&s.w, Call::Redeem { vid: 42, ixs: vec![Ix::Transfer { mint: MINT, amount: 50 }], ap: vec![] });
    let freeze = Call::Freeze { ap: vec![] }.signed(&s.w, &[(3, &dev[3])]);
    s = step(&s, &freeze).expect("one device freezes");
    assert!(s.w.frozen);
    assert_eq!(step(&s, &voucher).err(), Some(Refusal::Quorum));
    assert_eq!(step(&s, &q(&s.w, transfer(1))).err(), Some(Refusal::Frozen));
    s = step(&s, &q(&s.w, Call::Unfreeze { ap: vec![] })).expect("quorum unfreezes");
    assert_eq!(step(&s, &voucher).err(), Some(Refusal::Quorum));
    // A voucher signed at the new epoch redeems once.
    let fresh = q(&s.w, Call::Redeem { vid: 43, ixs: vec![Ix::Transfer { mint: MINT, amount: 50 }], ap: vec![] });
    s = step(&s, &fresh).expect("fresh voucher");
    assert_eq!(step(&s, &fresh).err(), Some(Refusal::Spent));
    assert!(inv(&s));

    // Recovery. Guardians 0 and 1 collude on a request for their own keyset: before its event
    // the releases do nothing, and the devices cancel it.
    let thief = Keyset::of(&[&dev[4], &dev[5]], 2, 1);
    let forged = Call::PostRecovery { by: 1, ks: thief.clone(), sig: poster[0].sign(&post_msg(&s.w, 1, &thief)) };
    assert_eq!(step(&s, &forged).err(), Some(Refusal::Poster));
    s = step(&s, &post(&s.w, 0, &thief)).expect("a poster posts");
    let lane0 = lane_of(&s, 0);
    let early = Call::FinishRecovery { slot: 0, rels: vec![(0, g[0].release(lane0)), (1, g[1].release(lane0))] };
    assert_eq!(step(&s, &early).err(), Some(Refusal::BeforeEvent));
    s = step(&s, &q(&s.w, Call::CancelRecovery { ap: vec![] })).expect("devices cancel");
    assert_eq!(step(&tick(&s, 2 * DAY), &early).err(), Some(Refusal::NoRequest));

    // Devices 2 and 3 are lost: the two left are below the quorum of three for every call.
    let lone = transfer(10).signed(&s.w, &[(0, &dev[0]), (1, &dev[1])]);
    assert_eq!(step(&s, &lone).err(), Some(Refusal::Quorum));

    // Poster 1 asks for devices 0, 1 and two new ones, and poster 0 for the thief's again, which nobody can
    // cancel now and which is in nobody's way. After two days two guardians release the first request's lane.
    let new_ks = Keyset::of(&[&dev[0], &dev[1], &dev[4], &dev[5]], 3, 1);
    s = step(&s, &post(&s.w, 1, &new_ks)).expect("post");
    s = step(&s, &post(&s.w, 0, &thief)).expect("post");
    let lane1 = lane_of(&s, 1);
    assert_ne!(lane_of(&s, 0), lane0, "a new request, a new lane");
    assert_ne!(lane0, lane1);
    let rel = |i: usize, lane| (i, g[i].release(lane));
    let finish = Call::FinishRecovery { slot: 1, rels: vec![rel(0, lane1), rel(2, lane1)] };
    assert_eq!(step(&tick(&s, 2 * DAY - 1), &finish).err(), Some(Refusal::BeforeEvent));
    s = tick(&s, 2 * DAY);
    // Releases of the cancelled request's lane, one guardian alone, and a seed that is not the
    // committed one do not satisfy the formula.
    let stale = Call::FinishRecovery { slot: 1, rels: vec![rel(0, lane0), rel(1, lane0)] };
    assert_eq!(step(&s, &stale).err(), Some(Refusal::Formula));
    let alone = Call::FinishRecovery { slot: 1, rels: vec![rel(1, lane1)] };
    assert_eq!(step(&s, &alone).err(), Some(Refusal::Formula));
    let mut forged = g[2].release(lane1);
    forged.seed[0] ^= 1;
    let forged = Call::FinishRecovery { slot: 1, rels: vec![rel(0, lane1), (2, forged)] };
    assert_eq!(step(&s, &forged).err(), Some(Refusal::Formula));
    let before = (s.acct, s.outflow, s.w.frozen, s.w.freeze_epoch);
    s = step(&s, &finish).expect("recovery after its event");
    assert_eq!(s.w.keyset, new_ks);
    assert_eq!((s.acct, s.outflow, s.w.frozen, s.w.freeze_epoch), before, "recovery moves nothing");

    // The new keyset spends; the lost device's signature, at its old position and epoch, does not count.
    let ns = |w: &Wallet, c: Call| c.signed(w, &[(0, &dev[0]), (2, &dev[4]), (3, &dev[5])]);
    s = step(&s, &ns(&s.w, transfer(10))).expect("recovered wallet spends");
    let with_lost = transfer(10).signed(&s.w, &[(0, &dev[0]), (1, &dev[1]), (2, &dev[2])]);
    assert_eq!(step(&s, &with_lost).err(), Some(Refusal::Quorum));
    assert!(inv(&s));

    // A new policy starts a new window, so it waits until no allowance is outstanding.
    let approve = ns(&s.w, Call::Exec { ixs: vec![Ix::Approve { mint: MINT, delegate: DELEGATE, amount: 40 }], ap: vec![] });
    s = step(&s, &approve).expect("approve");
    let wider = Policy { cap: 2_000, ..s.w.policy };
    let rotate = |w: &Wallet| ns(w, Call::Rotate { ks: w.keyset.clone(), policy: wider, ap: vec![] });
    assert_eq!(step(&s, &rotate(&s.w)).err(), Some(Refusal::Allowance));
    s = step(&s, &ns(&s.w, Call::Exec { ixs: vec![Ix::Revoke { mint: MINT }], ap: vec![] })).expect("revoke");
    let epoch = s.w.keyset_epoch;
    let pre_rotation = ns(&s.w, transfer(10));
    s = step(&s, &rotate(&s.w)).expect("rotate to the wider policy");
    assert_eq!((s.w.policy, s.w.charged, s.outflow, s.w.keyset_epoch), (wider, 0, 0, epoch + 1));
    assert_eq!(step(&s, &pre_rotation).err(), Some(Refusal::Quorum));
    assert!(inv(&s));
}

/// Bytes of one stripped call on the L2: the operation, a wallet index, the instructions and a
/// one-byte mask of the signing positions (the audit of which devices signed).
fn stripped_bytes(ixs: &[Ix]) -> usize {
    1 + 4 + encode_ixs(ixs).len() + 1
}

#[test]
fn stripped_batch_bytes_and_a_residue_proof_of_one_signature() {
    let dev: Vec<Device> = (1..=4).map(Device::new).collect();
    let guardians: Vec<Guardian> = (0..3).map(|i| Guardian::commit(101 + i, [0x60 + i as u8; 32], CHAIN, 1, 8)).collect();
    let g: Vec<&Guardian> = guardians.iter().collect();
    let mut s = wallet(&[&dev[0], &dev[1], &dev[2], &dev[3]], &g, &[]);
    let k = s.w.keyset.k;

    // A batch of 16 sequenced transfers, each signed by three devices.
    let n_calls = 16;
    let mut calls = Vec::new();
    let t_sign = Instant::now();
    for i in 0..n_calls {
        let c = Call::Exec { ixs: vec![Ix::Transfer { mint: MINT, amount: 10 + i }], ap: vec![] }
            .signed(&s.w, &[(0, &dev[0]), (1, &dev[1]), (3, &dev[3])]);
        s = step(&s, &c).expect("batch call");
        calls.push(c);
    }
    let t_sign = t_sign.elapsed();

    // Every signature again, timed through the FIPS 204 verifier alone.
    let mut sigs = 0usize;
    let t_verify = Instant::now();
    let mut replay = wallet(&[&dev[0], &dev[1], &dev[2], &dev[3]], &g, &[]);
    for c in &calls {
        let (m, _, ap) = c.auth(&replay.w).unwrap();
        let msg = encode_auth(&m);
        for (i, sig) in ap {
            assert!(mldsa65::verify(&replay.w.keyset.devices[*i], &msg, CTX, sig));
            sigs += 1;
        }
        replay = step(&replay, c).unwrap();
    }
    let t_verify = t_verify.elapsed();
    assert_eq!(sigs, n_calls as usize * k);

    let ixs0 = [Ix::Transfer { mint: MINT, amount: 10 }];
    let body = stripped_bytes(&ixs0);
    let auth_l1 = k * (1 + SIG_BYTES);
    assert!(auth_l1 > LEGACY_PACKET && auth_l1 > V1_PACKET);
    assert!(SIG_BYTES + body > LEGACY_PACKET && SIG_BYTES + body <= V1_PACKET);

    // One device signature as a residue-circuit proof: the statement is the key and FIPS 204's
    // formatted message (context included).
    let (m, _, ap) = calls[0].auth(&wallet(&[&dev[0], &dev[1], &dev[2], &dev[3]], &g, &[]).w).unwrap();
    let m_prime = format_message(&encode_auth(&m), CTX).unwrap();
    let pk = &dev[0].pk;
    let tr = verify_trace(pk, &m_prime, &ap[0].1).expect("decodes");
    let st = Statement::for_message(pk, &m_prime).expect("public key");
    let circuit = MlDsaCircuit::residue();
    let t0 = Instant::now();
    let proof = circuit.prove_assignment(&circuit.assign(&st, &Choices::honest(&tr)), &mut XofRng::from_seed([5; 32]));
    let t_prove = t0.elapsed();
    let t0 = Instant::now();
    circuit.verify_message(pk, &m_prime, &proof).expect("residue proof verifies");
    let t_pverify = t0.elapsed();
    let proof_bytes = proof.to_bytes().len();
    // The proof is bound to the message: another call's bytes are refused.
    let (m2, _, _) = calls[1].auth(&replay.w).unwrap();
    let other = format_message(&encode_auth(&m2), CTX).unwrap();
    assert!(circuit.verify_message(pk, &other, &proof).is_err());

    let n = n_calls as usize;
    println!("pq wallet batch: {n} calls, {k}-of-4 ML-DSA-65 devices ({sigs} signatures)");
    println!("  per call on L1: {} authorization bytes ({k} x (1 + {SIG_BYTES})); limits {LEGACY_PACKET} legacy, {V1_PACKET} v1", auth_l1);
    println!("  per call stripped: {body} bytes (op, wallet index, instructions, signer mask), 0 signature bytes");
    println!("  batch: L1 {} authorization bytes, stripped {} bytes in all", n * auth_l1, n * body);
    println!(
        "  signing {:?} per signature, FIPS 204 verify {:?} per signature",
        t_sign / sigs as u32,
        t_verify / sigs as u32
    );
    println!(
        "  residue proof of one signature: {proof_bytes} bytes, prove {t_prove:?}, verify {t_pverify:?}, rows {}",
        circuit.rows()
    );
}

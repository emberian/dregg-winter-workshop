// SPDX-License-Identifier: AGPL-3.0-or-later
//! What shows L1 the claims that a batch's proof leaves.
//!
//! A vault that settles by proofs takes nobody's word for a claim: its program establishes each ([`claim_run`]), in an account that `CHECK_SETTLE` reads beside the
//! check of the proof. An action that would leave a claim L1 cannot establish is refused before it is in a batch ([`crate::book::Env::shows`]), so three kinds are left:
//!
//! * what somebody put into L1's queue and the ledger could not take in: a message, or an account whose place is taken. Anybody can put such an entry there, no batch may leave
//!   it out, and the claim that it does not stay is one call of the L1 program;
//! * a leg of an account under an Ed25519 key, by its signature;
//! * a leg of the account of private notes and of the pool that it trades with ([`claim_run::shielded`]). The program carries the account's rule out itself, in some tens of
//!   calls, and the owners' proofs are checked beside it, each in an account of the verifier's program that the account's key names ([`SlabCheck`]).
//!
//! A leg of a ledger inside this one ([`crate::below`]) is none of them, nor is that of a pool whose key names the shape of its proofs, with the legs of its orders
//! ([`crate::book::ProvedPoolEnv`]): the proof that L1 is given has taken in the proofs that show them ([`crate::core::inside`]).

use dsig_solana_wire::bridge_vault::{
    CLAIMS_BEGIN, CLAIMS_CONSENT, CLAIMS_GO, CLAIMS_LEG, CLAIMS_NOTES, CLAIMS_NOTES_GO, CLAIMS_OPENED, CLAIMS_POOL, CLAIMS_SPENT, CLAIMS_STEP, CLAIMS_STUCK, CLAIMS_WRITE,
};
use dsig_solana_wire::claim_run::{self, Head, Prog, RECORD, Refused, Tx, shielded, stuck};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::prover::ProvedSlab;
use dsig_solana_wire::semvm::machine;
use panzk_zkvm::sbpf_zk_exec::cpi::{derive_address, on_curve};
use panzk_zkvm::solana_squared::evidence::{Address, Proof, StepChain};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::shielded_amm::checked_stage;
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::l1_claims::{Script, Show, Signed, opening, programs, script};
use serde::{Deserialize, Serialize};

use crate::book::Env;
use std::fmt;

/// Bytes written in one call, and the compute units of one that carries a leg or transaction on.
const PIECE: usize = 3_400;
const LEG_UNITS: u32 = 1_300_000;
const GO_UNITS: u32 = 1_200_000;

/// Bytes that the account of a batch's claims has at the most. Whoever settles lends its rent ([`crate::l1::MOST_LENT`]), and a batch that asked for more would stop the network for want of it. The
/// account holds the longest leg of private notes: some 16 to 30 kB for each nullifier that the leg records, more as the network gets older, and 50 bytes for each that anybody recorded in the last two
/// epochs of nullifiers. So its size is in the hands of whoever spends, and what would take it past this is in no batch: the owner's note is not spent, and there is room again when the epochs are over
/// ([`Shown::and_over`], [`crate::book::Env::orders_that_fit`]). Every member asks the same.
pub const MOST_OF_CLAIMS: usize = 384 << 10;
/// What of it is kept for those who take their notes out: neither trades nor renewals fill it, so an exit waits behind other exits alone.
pub const KEPT_FOR_EXITS: usize = 64 << 10;
/// And what is kept for trades, which renewals do not fill. A renewal pays no fee: with one, whoever sees it would know whether the note is of lamports, since a spend shows the asset of what leaves it. So
/// however many somebody sends, a batch clears some four orders.
pub const KEPT_FOR_TRADES: usize = 128 << 10;

/// One call of the program on the account of claims.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Call {
    /// Its opcode and data. Where `signed` is not empty the byte after the opcode is the place of the signatures' instruction, which whoever sends it fills in.
    pub data: Vec<u8>,
    pub signed: Vec<Signed>,
}

/// A proof that the verifier's program checks, in an account of its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabCheck {
    pub verifier: Address,
    pub proof: ProvedSlab,
}

/// A transparent child batch proof (`CLAIMS_STEP`) and its optional nested child claims script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepCheck {
    pub proof: Vec<u64>,
    pub child: Option<Box<Shown>>,
}

/// Context needed to replay Solana transactions (`CLAIMS_GO`) and child settlements (`CLAIMS_STEP`) locally.
#[derive(Clone, Copy)]
pub struct ReplayCtx<'a> {
    pub progs: &'a [Vec<u64>],
    pub vault_exec: [u8; 32],
    pub step_key: Option<(&'a [u64], &'a [u64])>,
}

impl ReplayCtx<'_> {
    pub fn empty() -> Self {
        Self { progs: &[], vault_exec: [0; 32], step_key: None }
    }
}

/// The data of `CLAIMS_OPEN` and the calls after it, in the claims' order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    /// Bytes of the account.
    pub space: usize,
    pub opening: Vec<u8>,
    pub calls: Vec<Call>,
    /// By the order of the calls that take them.
    pub checks: Vec<SlabCheck>,
    /// Child batch proofs in the order of `CLAIMS_STEP` calls.
    pub steps: Vec<StepCheck>,
}

/// The peer wire is one hex string. Encode the borrowed fields into the serializer
/// without first cloning every call and proof or building a second binary script.
struct Hex<'a>(&'a Shown);

impl fmt::Display for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut buf = [0; 4096];
        self.0.write(|b| {
            for piece in b.chunks(buf.len() / 2) {
                let out = &mut buf[..piece.len() * 2];
                hex::encode_to_slice(piece, out).expect("two digits per byte");
                f.write_str(std::str::from_utf8(out).expect("hex is ASCII"))?;
            }
            Ok(())
        })
    }
}

impl Serialize for Shown {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&Hex(self))
    }
}

impl<'de> Deserialize<'de> for Shown {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct ScriptHex;
        impl serde::de::Visitor<'_> for ScriptHex {
            type Value = Shown;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a batch's claims in hex")
            }

            fn visit_str<E: serde::de::Error>(self, s: &str) -> Result<Shown, E> {
                Shown::read(Fields::Hex(s.as_bytes())).ok_or_else(|| E::custom("not what shows a batch's claims"))
            }
        }
        d.deserialize_str(ScriptHex)
    }
}

/// One parser for the shelf and the peer wire. Check each length against
/// both its limit and the remaining input before allocating that field.
enum Fields<'a> {
    Binary(&'a [u8]),
    Hex(&'a [u8]),
}

impl<'a> Fields<'a> {
    fn is_empty(&self) -> bool {
        match self {
            Self::Binary(b) | Self::Hex(b) => b.is_empty(),
        }
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (b, count) = match self {
            Self::Binary(b) => (b, n),
            Self::Hex(b) => (b, n.checked_mul(2)?),
        };
        let (field, rest) = b.split_at_checked(count)?;
        *b = rest;
        Some(field)
    }

    fn fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        let b = self.take(N)?;
        match self {
            Self::Binary(_) => b.try_into().ok(),
            Self::Hex(_) => {
                let mut field = [0; N];
                hex::decode_to_slice(b, &mut field).ok()?;
                Some(field)
            }
        }
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.fixed()?))
    }

    fn vec(&mut self, limit: usize) -> Option<Vec<u8>> {
        let n = self.u32()? as usize;
        if n > limit {
            return None;
        }
        let b = self.take(n)?;
        match self {
            Self::Binary(_) => Some(b.to_vec()),
            Self::Hex(_) => hex::decode(b).ok(),
        }
    }
}

impl From<Shown> for String {
    fn from(s: Shown) -> String {
        Hex(&s).to_string()
    }
}

impl TryFrom<String> for Shown {
    type Error = String;
    fn try_from(s: String) -> Result<Self, String> {
        Shown::read(Fields::Hex(s.as_bytes())).ok_or_else(|| "not what shows a batch's claims".into())
    }
}

/// Bytes that a leg may take whose op is of this kind ([`dsig_solana_wire::claim_run::shielded::Op`]): 0 pays into notes and spends none, 1 takes a note out.
fn may_take(most: usize, kind: Option<u8>) -> usize {
    match kind {
        Some(0 | 1) => most,
        Some(2 | dsig_solana_wire::claim_run::shielded::PAYWORD) => most.saturating_sub(KEPT_FOR_EXITS + KEPT_FOR_TRADES),
        _ => most.saturating_sub(KEPT_FOR_EXITS),
    }
}

/// An account's words as bytes.
fn slice(w: &mut [u64]) -> &mut [u8] {
    // SAFETY: words are bytes.
    unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), 8 * w.len()) }
}

impl Shown {
    /// For the claims of a batch of `env`'s ledger, given their proofs; `None` where it leaves L1 none.
    pub fn of(env: &Env, claims: &[Claim], proofs: &[Proof]) -> Result<Option<Self>, String> {
        Ok(Self::and_over(env, claims, proofs)?.map(|s| s.0))
    }

    /// The same, and by how many bytes a leg is longer than those of its kind may be ([`MOST_OF_CLAIMS`]).
    /// Under the global dynamic-depth nullifier tree `leg.ended` is always `0`.
    pub(crate) fn and_over(env: &Env, claims: &[Claim], proofs: &[Proof]) -> Result<Option<(Self, usize)>, String> {
        if claims.len() != proofs.len() {
            return Err(format!("{} proofs of {} claims", proofs.len(), claims.len()));
        }
        if env.proves_claims() {
            return Ok(None);
        }
        let inside = crate::core::taken_in(proofs).collect::<Vec<_>>();
        for group in crate::core::inside(&inside)? {
            if let crate::core::Inside::Issue(at, issue) = group {
                if !env.proved || !env.venues || env.code_below().is_err() { return Err("rights need a recursive venues root".into()); }
                issue.checked(&env.inst, &claims[at..at + issue.count()])?;
            }
        }
        for (i, (claim, proof)) in claims.iter().zip(proofs).enumerate() {
            if let Proof::Proven(t) = proof {
                if !env.proved || env.code_below().is_err() {
                    return Err("a program leg needs a recursive proof root".into());
                }
                t.check_node(&env.inst, claim)?;
            }
            if let Proof::Door(w) = proof {
                if !env.proved || env.code_below().is_err() {
                    return Err("the doors need a recursive proof root".into());
                }
                w.check(&env.inst, claim)?;
            }
            if let Proof::Directory(w) = proof {
                if !env.proved || env.code_below().is_err() {
                    return Err("a bound directory or studio leg needs a recursive proof root".into());
                }
                w.check(&env.inst, claim)?;
            }
            if let Proof::NoteBox(b) = proof {
                if !env.proved || env.code_below().is_err() {
                    return Err("a note box leg needs a recursive proof root".into());
                }
                let Some(Proof::Shielded(leg)) = proofs.get(i + 1) else {
                    return Err("a note box needs its shielded companion on L1".into());
                };
                b.check_paired(claim, claims.get(i + 1))?;
                let pool = env.pool.as_ref().ok_or("no account of private notes")?;
                let panzk_zkvm::solana_squared::shielded_amm::Op::Shield { notes, .. } = &leg.op else {
                    return Err("a note box must make a note".into());
                };
                if pool.notes != b.notes || pool.shielded != leg.key
                    || !matches!(notes.as_slice(), [n] if n.commitment() == b.note && n.amount == b.lamports)
                {
                    return Err("a shield for another invoice".into());
                }
            }
            if let Proof::ProvedAgent(leg) = proof {
                if !env.proved || env.code_below().is_err() {
                    return Err("a proved agent leg needs a recursive proof root".into());
                }
                let shape = env.world.agents.shape.ok_or("this network names no proof shape for agents")?;
                let key = panzk_zkvm::solana_squared::agent::book::key(&leg.terms, shape);
                if !matches!(claim, Claim::Leg { vk, before, .. } if *vk == key.bound_vk() && *before == leg.before.root()) {
                    return Err("a leg of another account than this agent's".into());
                }
                let place = panzk_zkvm::solana_squared::step::closing::Place::of(&env.inst, claim).ok_or("a claim that is no agent's leg")?;
                leg.run_in_room(&place)?;
            }
            if let Proof::Mosaic(t) = proof {
                if !env.venues || !inside.is_empty() {
                    return Err("venue legs require the direct venue proof".into());
                }
                t.check_node(claim)?;
            }
        }
        let (claims, proofs): (Vec<Claim>, Vec<Proof>) = claims.iter().zip(proofs).filter(|c| !crate::core::is_taken_in(c.1) && !matches!(c.1, Proof::Mosaic(_))).map(|(c, p)| (c.clone(), p.clone())).unzip();
        if claims.is_empty() {
            return Ok(None);
        }
        let s = script(&env.world, &env.of, &claims, &proofs, &Default::default())?;
        Self::made(env, &env.of, &env.instance, &s).map(Some)
    }

    /// Of the script `s` for the ledger `of`, which `who` stands for.
    fn made(env: &Env, of: &StepChain, who: &Address, s: &Script) -> Result<(Self, usize), String> {
        let open_data = opening(&env.world, of, s)?;
        let (shown, over) = Self::made_with_opening(env, who, open_data, s)?;
        if !shown.steps.is_empty() || shown.has_solana() {
            let progs = env.solana.as_ref().map(programs).unwrap_or_default();
            let room_key = if shown.steps.is_empty() { None } else { Some(crate::core::room_key(env.profile(), &env.l1_room)?) };
            let ctx = ReplayCtx {
                progs: &progs,
                vault_exec: env.execution_digest,
                step_key: room_key.as_ref().map(|[k, b]| (k.as_slice(), b.as_slice())),
            };
            shown.replay_with(&[0; 32], who, shown.calls.len(), &ctx, |_, _, _, _, _| {})?;
        }
        Ok((shown, over))
    }

    fn made_with_opening(env: &Env, who: &Address, open_data: Vec<u8>, s: &Script) -> Result<(Self, usize), String> {
        let (mut calls, mut checks, mut steps, mut over) = (Vec::new(), Vec::new(), Vec::new(), 0);
        let plain = |data| Call { data, signed: vec![] };
        let progs = env.solana.as_ref().map(programs).unwrap_or_default();
        let records = hash_records(&progs)?;
        let parsed_progs: Vec<Prog<'_>> = progs
            .iter()
            .map(|w| Prog::read(w).ok_or_else(|| "a program L1 does not run".to_string()))
            .collect::<Result<_, _>>()?;
        // The account of claims as L1 has it after a child's leg ([`claim_run::step_child`]): the claims wait for the evidence of the leg's own transaction, and an account
        // goes down to or comes up from that child alone. So the transaction shown next is carried out over it, and not over an account that has heard of no child.
        let mut after_step: Option<Vec<u64>> = None;
        for (i, show) in s.shows.iter().enumerate() {
            let waiting = after_step.take();
            match show {
                Show::Stuck(p) if p.message.is_empty() && p.accounts.is_empty() && p.paths.is_empty() => calls.push(plain([&[CLAIMS_STUCK][..], &p.data].concat())),
                // A call with a message: L1 has the message in the memory of the claims, and of one that is carried out there and stops ([`stuck::STOPS`]) its accounts as
                // they were and what opens each under the root, as `StuckProof::run` gives them to a member.
                Show::Stuck(p) => {
                    let at = claim_run::data_at(s.stack, s.heap);
                    for (k, piece) in p.message.chunks(PIECE).enumerate() {
                        calls.push(plain([&[CLAIMS_WRITE][..], &((k * PIECE) as u32).to_le_bytes(), piece].concat()));
                    }
                    for (k, piece) in p.accounts.chunks(PIECE).enumerate() {
                        calls.push(plain([&[CLAIMS_WRITE][..], &((at + k * PIECE) as u32).to_le_bytes(), piece].concat()));
                    }
                    calls.push(plain([&[CLAIMS_STUCK][..], &p.data].concat()));
                    calls.extend(p.paths.iter().map(|path| plain([&[CLAIMS_OPENED][..], path].concat())));
                    // How many cranks carry the message out to where it stops is seen by doing so.
                    let mut w = vec![0u64; s.space / 8];
                    let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
                    let rec_n = if matches!(open_data.get(56), Some(&1 | &2)) { records.len() } else { 0 };
                    claim_run::open(h, m, &[0; 32], who, &open_data, rec_n, |j| records.get(j).copied()).map_err(|e| format!("the opening of the claims: {e:?}"))?;
                    claim_run::write(h, m, 0, &p.message).map_err(|e| format!("claim {i}: {e:?}"))?;
                    claim_run::write(h, m, at, &p.accounts).map_err(|e| format!("claim {i}: {e:?}"))?;
                    stuck::stuck(h, m, &p.data).map_err(|e| format!("claim {i}: {e:?}"))?;
                    for path in &p.paths {
                        stuck::opened(h, m, path).map_err(|e| format!("claim {i}: {e:?}"))?;
                    }
                    let mut cranks = 0;
                    while h.phase != claim_run::IDLE {
                        if cranks == 256 {
                            return Err(format!("claim {i}: a call that does not run exceeded L1 crank bound"));
                        }
                        cranks += 1;
                        let mut tx = Tx::of(
                            h,
                            m,
                            |seeds, program| derive_address(&seeds.iter().map(|s| s.to_vec()).collect::<Vec<_>>(), program),
                            on_curve,
                        );
                        let prog = tx.wants().map(|j| &parsed_progs[j]);
                        calls.push(plain([&[CLAIMS_GO][..], &GO_UNITS.to_le_bytes()].concat()));
                        tx.go(prog, u64::from(GO_UNITS)).map_err(|e| format!("claim {i}: {e:?}"))?;
                    }
                }
                Show::Call { op: CLAIMS_POOL, data, .. } => calls.push(plain([&[CLAIMS_POOL][..], data].concat())),
                Show::Call { op: op @ (CLAIMS_LEG | CLAIMS_CONSENT), data, signed } => calls.push(Call { data: [&[*op, 0][..], data].concat(), signed: signed.clone() }),
                Show::Notes { verifier, begin, leg } => {
                    let at = claim_run::data_at(s.stack, s.heap);
                    let takes = claim_run::space(s.stack, s.heap, leg.space(), 0) - leg.ended;
                    over = over.max(takes.saturating_sub(may_take(env.most_claims, leg.op.get(dsig_solana_wire::note_out::KEY).copied())));
                    for (from, b) in leg.writes() {
                        for (k, piece) in b.chunks(PIECE).enumerate() {
                            calls.push(plain([&[CLAIMS_WRITE][..], &((at + from + k * PIECE) as u32).to_le_bytes(), piece].concat()));
                        }
                    }
                    calls.push(plain([&[CLAIMS_NOTES][..], begin].concat()));
                    calls.extend((0..leg.proofs.len()).map(|k| plain(vec![CLAIMS_SPENT, k as u8])));
                    checks.extend(leg.proofs.iter().map(|p| SlabCheck { verifier: *verifier, proof: p.clone() }));
                    // How many it takes is seen by carrying it out.
                    let mut w = vec![0u64; s.space / 8];
                    let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
                    let rec_n = if matches!(open_data.get(56), Some(&1 | &2)) { records.len() } else { 0 };
                    claim_run::open(h, m, &[0; 32], who, &open_data, rec_n, |j| records.get(j).copied()).map_err(|e| format!("the opening of the claims: {e:?}"))?;
                    let n = leg.run(h, m, at, begin, verifier, u64::from(LEG_UNITS)).map_err(|e| format!("claim {i}: {e:?}"))?;
                    calls.extend((0..n).map(|_| plain([&[CLAIMS_NOTES_GO][..], &LEG_UNITS.to_le_bytes()].concat())));
                }
                Show::Transaction { message, accounts, begin, signed, ordered } => {
                    let at = claim_run::data_at(s.stack, s.heap);
                    for (k, piece) in message.chunks(PIECE).enumerate() {
                        calls.push(plain([&[CLAIMS_WRITE][..], &((k * PIECE) as u32).to_le_bytes(), piece].concat()));
                    }
                    for (k, piece) in accounts.chunks(PIECE).enumerate() {
                        calls.push(plain([&[CLAIMS_WRITE][..], &((at + k * PIECE) as u32).to_le_bytes(), piece].concat()));
                    }
                    if *ordered {
                        calls.push(plain([&[CLAIMS_BEGIN, 255][..], begin].concat()));
                    } else {
                        calls.push(Call { data: [&[CLAIMS_BEGIN, 0][..], begin].concat(), signed: signed.clone() });
                    }
                    // Count the exact `CLAIMS_GO` cranks needed to execute the transaction on L1.
                    let mut w = match waiting {
                        Some(w) => w,
                        None => {
                            let mut w = vec![0u64; s.space / 8];
                            let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
                            claim_run::open(h, m, &[0; 32], who, &open_data, records.len(), |j| records.get(j).copied())
                                .map_err(|e| format!("the opening of the claims: {e:?}"))?;
                            w
                        }
                    };
                    let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
                    claim_run::write(h, m, 0, message).map_err(|e| format!("claim {i}: {e:?}"))?;
                    claim_run::write(h, m, at, accounts).map_err(|e| format!("claim {i}: {e:?}"))?;
                    let by = |k: &Address, msg: &[u8]| signed.iter().any(|s| s.0 == *k && s.2 == msg && signed_by(k, msg, &s.1));
                    claim_run::begin(h, m, begin, (!*ordered).then_some(by)).map_err(|e| format!("claim {i}: {e:?}"))?;
                    for _ in 0..256 {
                        let mut tx = Tx::of(
                            h,
                            m,
                            |seeds, program| derive_address(&seeds.iter().map(|s| s.to_vec()).collect::<Vec<_>>(), program),
                            on_curve,
                        );
                        let prog = tx.wants().map(|j| &parsed_progs[j]);
                        calls.push(plain([&[CLAIMS_GO][..], &GO_UNITS.to_le_bytes()].concat()));
                        if tx.go(prog, u64::from(GO_UNITS)).map_err(|e| format!("claim {i}: {e:?}"))? {
                            break;
                        }
                    }
                    if h.phase != claim_run::IDLE {
                        return Err(format!("claim {i}: transaction exceeded L1 crank bound"));
                    }
                }
                Show::Step { message, data, proof, child_opening, child_script } => {
                    let first = calls.len();
                    for (k, piece) in message.chunks(PIECE).enumerate() {
                        calls.push(plain([&[CLAIMS_WRITE][..], &((k * PIECE) as u32).to_le_bytes(), piece].concat()));
                    }
                    let child = match (child_opening, child_script) {
                        (Some(co), Some(cs)) => Some(Box::new(Self::made_with_opening(env, who, co.clone(), cs)?.0)),
                        _ => None,
                    };
                    let mut full = Vec::with_capacity(1 + data.len() + 4 + env.vault_keys.len());
                    full.push(CLAIMS_STEP);
                    full.extend_from_slice(data);
                    full.extend_from_slice(&(env.vault_keys.len() as u32).to_le_bytes());
                    full.extend_from_slice(&env.vault_keys);
                    calls.push(plain(full));
                    let step = StepCheck { proof: proof.clone(), child };
                    // The leg as L1 takes it, by the program's own code and the check of the child's proof, in an account of its own.
                    let [key, book] = crate::core::room_key(env.profile(), &env.l1_room)?;
                    let ctx = ReplayCtx { progs: &progs, vault_exec: env.execution_digest, step_key: Some((&key, &book)) };
                    let mut w = vec![0u64; s.space / 8];
                    let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
                    claim_run::open(h, m, &[0; 32], who, &open_data, records.len(), |j| records.get(j).copied())
                        .map_err(|e| format!("the opening of the claims: {e:?}"))?;
                    for call in &calls[first..] {
                        run(h, m, call, None, Some(&step), who, &parsed_progs, &ctx).map_err(|e| format!("claim {i}: {e:?}"))?;
                    }
                    after_step = Some(w);
                    steps.push(step);
                }
                _ => return Err(format!("claim {i}: one that L1 is not shown here")),
            }
        }
        Ok((Shown { space: s.space, opening: open_data, calls, checks, steps }, over))
    }

    /// Whether `opening` configures Solana program execution (`solana_flag == 1` or `2`).
    pub(crate) fn has_solana(&self) -> bool {
        matches!(self.opening.get(56), Some(&1 | &2))
    }

    /// The account of `payer` for `vault` after the opening and after each call, by the program's own code. A signature has to be good. That the proofs of `checks` are is
    /// the verifier's program's to say, and is taken here.
    pub fn states(&self, payer: &Address, vault: &Address) -> Result<Vec<Vec<u64>>, String> {
        let mut all = Vec::new();
        self.replay_with(payer, vault, self.calls.len(), &ReplayCtx::empty(), |_, _, _, _, w| all.push(w.to_vec()))?;
        Ok(all)
    }

    /// Validate the complete script before sending anything. Repeated writes may
    /// leave identical bytes, so resume after the *last* match, with its proof count.
    pub(crate) fn resume(&self, payer: &Address, vault: &Address, held: Option<&[u8]>) -> Result<Option<(usize, usize)>, String> {
        Ok(self.resume_with(payer, vault, held, &ReplayCtx::empty())?.map(|(n, spent, _)| (n, spent)))
    }

    pub(crate) fn resume_with(
        &self,
        payer: &Address,
        vault: &Address,
        held: Option<&[u8]>,
        ctx: &ReplayCtx<'_>,
    ) -> Result<Option<(usize, usize, usize)>, String> {
        let mut at = None;
        self.replay_with(payer, vault, self.calls.len(), ctx, |n, spent, step_spent, _, w| {
            if held.is_some_and(|b| b == bytes(w)) {
                at = Some((n, spent, step_spent));
            }
        })?;
        Ok(at)
    }

    /// Return the optional deployed-program index needed by each call (`Some(i)` for `CLAIMS_GO` running program `i`).
    pub(crate) fn wants_with(&self, payer: &Address, vault: &Address, ctx: &ReplayCtx<'_>) -> Result<Vec<Option<usize>>, String> {
        let mut out = vec![None; self.calls.len()];
        self.replay_with(payer, vault, self.calls.len(), ctx, |n, _, _, want, _| {
            if n > 0 {
                out[n - 1] = want;
            }
        })?;
        Ok(out)
    }

    /// Only a failed submission needs the exact account before its transaction.
    pub(crate) fn after(&self, payer: &Address, vault: &Address, n: usize) -> Result<Vec<u64>, String> {
        self.after_with(payer, vault, n, &ReplayCtx::empty())
    }

    pub(crate) fn after_with(&self, payer: &Address, vault: &Address, n: usize, ctx: &ReplayCtx<'_>) -> Result<Vec<u64>, String> {
        self.replay_with(payer, vault, n, ctx, |_, _, _, _, _| {})
    }

    fn replay_with(
        &self,
        payer: &Address,
        vault: &Address,
        n: usize,
        ctx: &ReplayCtx<'_>,
        mut see: impl FnMut(usize, usize, usize, Option<usize>, &[u64]),
    ) -> Result<Vec<u64>, String> {
        let records = if self.has_solana() { hash_records(ctx.progs)? } else { Vec::new() };
        let parsed_progs: Vec<Prog<'_>> = if self.has_solana() {
            ctx.progs
                .iter()
                .map(|w| Prog::read(w).ok_or_else(|| "a program L1 does not run".to_string()))
                .collect::<Result<_, _>>()?
        } else {
            Vec::new()
        };
        let mut w = vec![0u64; self.space / 8];
        {
            let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
            claim_run::open(h, m, payer, vault, &self.opening, records.len(), |i| records.get(i).copied())
                .map_err(|e| format!("the opening of the claims: {e:?}"))?;
        }
        see(0, 0, 0, None, &w);
        let mut checks = self.checks.iter();
        let mut steps = self.steps.iter();
        for (i, call) in self.calls.get(..n).ok_or("more calls than the script has")?.iter().enumerate() {
            let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
            let next_slab = matches!(call.data.first(), Some(&CLAIMS_SPENT)).then(|| checks.next()).flatten();
            let next_step = matches!(call.data.first(), Some(&CLAIMS_STEP)).then(|| steps.next()).flatten();
            let want = run(h, m, call, next_slab, next_step, vault, &parsed_progs, ctx)
                .map_err(|e| format!("call {i} of the claims: {e:?}"))?;
            see(i + 1, self.checks.len() - checks.len(), self.steps.len() - steps.len(), want, &w);
        }
        Ok(w)
    }

    /// The account when all is shown, for whoever checks as L1 does and pays for nothing.
    pub fn whole(&self, vault: &Address) -> Result<Vec<u64>, String> {
        self.whole_with(vault, &ReplayCtx::empty())
    }

    pub fn whole_with(&self, vault: &Address, ctx: &ReplayCtx<'_>) -> Result<Vec<u64>, String> {
        self.after_with(&[0; 32], vault, self.calls.len(), ctx)
    }

    fn write(&self, mut out: impl FnMut(&[u8]) -> fmt::Result) -> fmt::Result {
        fn field(out: &mut impl FnMut(&[u8]) -> fmt::Result, b: &[u8]) -> fmt::Result {
            out(&(b.len() as u32).to_le_bytes())?;
            out(b)
        }
        out(&(self.space as u64).to_le_bytes())?;
        field(&mut out, &self.opening)?;
        out(&(self.calls.len() as u32).to_le_bytes())?;
        for c in &self.calls {
            field(&mut out, &c.data)?;
            out(&(c.signed.len() as u32).to_le_bytes())?;
            for (k, s, m) in &c.signed {
                out(k)?;
                out(s)?;
                field(&mut out, m)?;
            }
        }
        out(&(self.checks.len() as u32).to_le_bytes())?;
        for SlabCheck { verifier, proof: p } in &self.checks {
            out(verifier)?;
            out(&p.vk_digest)?;
            out(&p.statements_root)?;
            out(&[p.security_tier])?;
            field(&mut out, &p.proof_bytes)?;
        }
        if !self.steps.is_empty() {
            out(&(self.steps.len() as u32).to_le_bytes())?;
            for StepCheck { proof, child } in &self.steps {
                out(&(proof.len() as u32).to_le_bytes())?;
                for w in proof {
                    out(&w.to_le_bytes())?;
                }
                match child {
                    None => out(&[0])?,
                    Some(c) => {
                        out(&[1])?;
                        let child_bytes = c.to_bytes();
                        field(&mut out, &child_bytes)?;
                    }
                }
            }
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::new();
        self.write(|part| { b.extend_from_slice(part); Ok(()) }).expect("writing to a Vec");
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        Self::read(Fields::Binary(b))
    }

    fn read(r: Fields<'_>) -> Option<Self> {
        Self::read_at(r, true)
    }

    /// `below` says whether batches of children may be among what is shown. They are among the claims of the vault's own ledger alone: L1 takes no leg of a child
    /// in the claims of a child (`claim_run::step_child` compares the configuration with the vault's own name), so what a peer sends is read one ledger deep and no deeper.
    fn read_at(mut r: Fields<'_>, below: bool) -> Option<Self> {
        const MOST: usize = 1 << 16;
        let (space, opening) = (usize::try_from(u64::from_le_bytes(r.fixed()?)).ok()?, r.vec(MOST)?);
        let mut s = Shown { space: Some(space).filter(|n| n % 8 == 0 && *n <= 10 << 20)?, opening, calls: vec![], checks: vec![], steps: vec![] };
        for _ in 0..r.u32()? {
            let mut c = Call { data: r.vec(MOST)?, signed: vec![] };
            for _ in 0..r.u32()? {
                c.signed.push((r.fixed()?, r.fixed()?, r.vec(MOST)?));
            }
            s.calls.push(c);
        }
        for _ in 0..r.u32()? {
            let (verifier, vk_digest, statements_root, security_tier) = (r.fixed()?, r.fixed()?, r.fixed()?, r.fixed::<1>()?[0]);
            s.checks.push(SlabCheck { verifier, proof: ProvedSlab { proof_bytes: r.vec(4 << 20)?, vk_digest, statements_root, batch_count: 1, security_tier } });
        }
        if !r.is_empty() {
            let count = r.u32()?;
            if !below || count == 0 || count > 16 {
                return None;
            }
            for _ in 0..count {
                let nwords = r.u32()? as usize;
                if nwords > 1 << 20 {
                    return None;
                }
                let mut proof = Vec::with_capacity(nwords);
                for _ in 0..nwords {
                    proof.push(u64::from_le_bytes(r.fixed()?));
                }
                let has_child = r.fixed::<1>()?[0];
                let child = match has_child {
                    0 => None,
                    1 => {
                        let cb = r.vec(4 << 20)?;
                        Some(Box::new(Self::read_at(Fields::Binary(&cb), false)?))
                    }
                    _ => return None,
                };
                s.steps.push(StepCheck { proof, child });
            }
        }
        r.is_empty().then_some(s)
    }
}

fn hash_records(progs: &[Vec<u64>]) -> Result<Vec<([u64; 4], [u64; 4], [u8; 50])>, String> {
    progs
        .iter()
        .map(|w| {
            let p = Prog::read(w).ok_or("a program L1 does not run")?;
            let digest = crate::l1::sealed_key_digest(w);
            let mut b = vec![0u64; RECORD / 8];
            let r = claim_run::record_mut(slice(&mut b)).expect("a record's size");
            r.begin(claim_run::dg(&digest), &p);
            r.hash(&p, u64::MAX).map_err(|e| format!("a program: {e:?}"))?;
            Ok(r.hashed().expect("hashed"))
        })
        .collect()
}

fn crank_check(key: &[u64], book: &[u64], proof: &[u64]) -> Result<Vec<u64>, Refused> {
    let h = HostKeccak256;
    let state = machine::state_words(key).ok_or(Refused::Shape)?;
    let named = crate::l1::sealed_key_digest(key);
    let mut check = vec![0u64; state + proof.len()];
    (check[machine::c::PHASE], check[machine::c::PROOF], check[machine::c::ABSORBED], check[machine::c::MAGIC]) =
        (machine::PROGRAM, proof.len() as u64, key[machine::k::ABSORBED], machine::CHECK_MAGIC);
    check[machine::c::KEY..machine::c::PHASE].copy_from_slice(&claim_run::dg(&named));
    check[state..].copy_from_slice(proof);
    let mut done = false;
    for _ in 0..1024 {
        done = machine::crank(&h, key, book, &mut check, 1 << 32, proof.len() as u64).map_err(|_| Refused::Signature)?;
        if done {
            break;
        }
    }
    if done && check[machine::c::PHASE] == machine::DONE { Ok(check) } else { Err(Refused::Signature) }
}

/// Make `call` as the program does, with the finished check `beside` of the proof that it takes.
/// Returns the optional deployed-program index wanted by a `CLAIMS_GO` call.
#[allow(clippy::too_many_arguments)]
fn run(
    h: &mut Head,
    m: &mut [u8],
    call: &Call,
    beside: Option<&SlabCheck>,
    step: Option<&StepCheck>,
    vault: &Address,
    progs: &[Prog<'_>],
    ctx: &ReplayCtx<'_>,
) -> Result<Option<usize>, Refused> {
    let (op, data) = call.data.split_first().ok_or(Refused::Shape)?;
    let by = |k: &Address, m: &[u8]| call.signed.iter().any(|s| s.0 == *k && s.2 == m && signed_by(k, m, &s.1));
    let word = |b: &[u8]| Some(u32::from_le_bytes(b.get(..4)?.try_into().ok()?));
    match *op {
        CLAIMS_STUCK => stuck::stuck(h, m, data).map(|()| None),
        CLAIMS_OPENED => stuck::opened(h, m, data).map(|()| None),
        CLAIMS_WRITE => claim_run::write(h, m, word(data).ok_or(Refused::Shape)? as usize, &data[4..]).map(|()| None),
        CLAIMS_LEG => claim_run::leg(h, data.get(1..).ok_or(Refused::Shape)?, by).map(|()| None),
        CLAIMS_CONSENT => claim_run::consent(h, data.get(1..).ok_or(Refused::Shape)?, by).map(|()| None),
        CLAIMS_BEGIN => {
            let (&idx, rest) = data.split_first().ok_or(Refused::Shape)?;
            claim_run::begin(h, m, rest, (idx != 255).then_some(by)).map(|()| None)
        }
        CLAIMS_GO => {
            let budget = u64::from(word(data).ok_or(Refused::Shape)?);
            let mut tx = Tx::of(
                h,
                m,
                |seeds, program| derive_address(&seeds.iter().map(|s| s.to_vec()).collect::<Vec<_>>(), program),
                on_curve,
            );
            let want = tx.wants();
            let prog = match want {
                Some(i) => Some(progs.get(i).ok_or(Refused::Chain)?),
                None => None,
            };
            tx.go(prog, budget).map(|_| want)
        }
        CLAIMS_STEP => {
            let s = step.ok_or(Refused::Signature)?;
            let (vk, book) = ctx.step_key.ok_or(Refused::Chain)?;
            let child_check = crank_check(vk, book, &s.proof)?;
            let child_words = s
                .child
                .as_ref()
                .map(|c| c.whole_with(vault, ctx).map_err(|_| Refused::Signature))
                .transpose()?;
            let child_head = child_words
                .as_deref()
                .map(|w| claim_run::head(machine::bytes(w)).ok_or(Refused::Shape))
                .transpose()?;
            claim_run::step_child(h, m, &HostKeccak256, &ctx.vault_exec, data, &child_check, child_head).map(|()| None)
        }
        CLAIMS_NOTES => shielded::begin(h, m, data).map(|()| None),
        CLAIMS_NOTES_GO => shielded::go(h, m, u64::from(word(data).ok_or(Refused::Shape)?)).map(|_| None),
        CLAIMS_POOL => shielded::pool(h, data).map(|()| None),
        CLAIMS_SPENT => {
            let c = beside.ok_or(Refused::Signature)?;
            shielded::spent(h, m, &HostKeccak256, &c.verifier, &checked_stage(&c.proof), *data.first().ok_or(Refused::Shape)?).map(|()| None)
        }
        _ => Err(Refused::Shape),
    }
}

/// Compute units to ask for `call` where it is one of several in a transaction, over what it takes.
pub fn units(call: &Call) -> u32 {
    match call.data[0] {
        CLAIMS_NOTES_GO => LEG_UNITS + 40_000,
        CLAIMS_GO => GO_UNITS + 40_000,
        // It hashes the whole account and up to 64 blocks of its path, at `claim_run::price::BLOCK` each, so it has a transaction of its own.
        CLAIMS_OPENED => GO_UNITS + 40_000,
        CLAIMS_STUCK | CLAIMS_STEP => 440_000,
        CLAIMS_WRITE => 12_000,
        CLAIMS_POOL => 120_000,
        // Digests of a key, a statement of some 90 words, and the op read again.
        _ => 250_000,
    }
}

/// The bytes of an account that [`Shown::states`] tells of.
pub fn bytes(state: &[u64]) -> &[u8] {
    machine::bytes(state)
}

#[test]
fn resume_validates_the_suffix_and_skips_repeated_writes() {
    let write = |b| Call { data: vec![CLAIMS_WRITE, 0, 0, 0, 0, b], signed: vec![] };
    let mut shown = Shown {
        space: claim_run::HEAD + claim_run::MESSAGE,
        opening: vec![0; 8 + 48 + 2], // zero stack and heap, book digest, no Solana or treasuries
        calls: vec![write(4), write(4), write(5), write(6)],
        checks: vec![],
        steps: vec![],
    };
    let (payer, vault) = ([0; 32], [7; 32]);
    // Exercise the streaming peer and shelf readers with the same wire and
    // reject a partial field or trailing bytes on either path.
    let raw = shown.to_bytes();
    let wire = hex::encode(&raw);
    assert_eq!(serde_json::to_string(&shown).unwrap(), format!("\"{wire}\""));
    assert_eq!(serde_json::from_str::<Shown>(&format!("\"{}\"", wire.to_uppercase())).unwrap(), shown);
    for i in 0..wire.len() {
        assert!(Shown::read(Fields::Hex(&wire.as_bytes()[..i])).is_none());
    }
    assert!(Shown::try_from(wire + "00").is_err());
    let all = shown.states(&payer, &vault).unwrap();
    assert_eq!(all.len(), 5);
    assert_eq!(shown.whole(&vault).unwrap(), all[4]);
    assert_eq!(shown.resume(&payer, &vault, None).unwrap(), None);
    assert_eq!(shown.resume(&[1; 32], &vault, Some(bytes(&all[0]))).unwrap(), None);
    for (n, w) in all.iter().enumerate() {
        let last = if n == 1 { 2 } else { n };
        assert_eq!(shown.resume(&payer, &vault, Some(bytes(w))).unwrap(), Some((last, 0)));
        assert_eq!(&shown.after(&payer, &vault, n).unwrap(), w);
    }
    assert!(shown.after(&payer, &vault, 5).is_err());
    // A child's batch is read beside the vault's own claims, and none beside a child's: what a peer nests deeper is not read at all.
    let plain = Shown { calls: vec![], ..shown.clone() };
    let one = Shown { steps: vec![StepCheck { proof: vec![1, 2], child: Some(Box::new(plain.clone())) }], ..plain.clone() };
    assert_eq!(Shown::from_bytes(&one.to_bytes()), Some(one.clone()));
    let two = Shown { steps: vec![StepCheck { proof: vec![3], child: Some(Box::new(one)) }], ..plain };
    assert_eq!(Shown::from_bytes(&two.to_bytes()), None);
    assert!(serde_json::from_str::<Shown>(&format!("\"{}\"", hex::encode(two.to_bytes()))).is_err());
    shown.calls.push(Call::default());
    assert!(shown.resume(&payer, &vault, Some(bytes(&all[1]))).is_err());
    assert!(shown.resume(&payer, &vault, None).is_err());
}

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

use dsig_solana_wire::bridge_vault::{CLAIMS_CONSENT, CLAIMS_LEG, CLAIMS_NOTES, CLAIMS_NOTES_GO, CLAIMS_POOL, CLAIMS_SPENT, CLAIMS_STUCK, CLAIMS_WRITE};
use dsig_solana_wire::claim_run::{self, Head, Refused, shielded, stuck};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::prover::ProvedSlab;
use dsig_solana_wire::semvm::machine;
use panzk_zkvm::solana_squared::evidence::{Address, Proof, StepChain};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::shielded_amm::checked_stage;
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::l1_claims::{Script, Show, Signed, opening, script};
use serde::{Deserialize, Serialize};

use crate::book::Env;
use std::fmt;

/// Bytes written in one call, and the compute units of one that carries a leg on.
const PIECE: usize = 3_400;
const LEG_UNITS: u32 = 1_300_000;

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

/// The data of `CLAIMS_OPEN` and the calls after it, in the claims' order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    /// Bytes of the account.
    pub space: usize,
    pub opening: Vec<u8>,
    pub calls: Vec<Call>,
    /// By the order of the calls that take them.
    pub checks: Vec<SlabCheck>,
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
        Some(2) => most.saturating_sub(KEPT_FOR_EXITS + KEPT_FOR_TRADES),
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
        let inside = crate::core::taken_in(proofs).collect::<Vec<_>>();
        crate::core::inside(&inside)?;
        for (claim, proof) in claims.iter().zip(proofs) {
            if let Proof::Proven(t) = proof {
                if !env.proved || env.code_below().is_err() {
                    return Err("a program leg needs a recursive proof root".into());
                }
                t.check_node(&env.inst, claim)?;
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
        let (mut calls, mut checks, mut over) = (Vec::new(), Vec::new(), 0);
        let plain = |data| Call { data, signed: vec![] };
        for (i, show) in s.shows.iter().enumerate() {
            match show {
                Show::Stuck(p) if p.message.is_empty() && p.accounts.is_empty() && p.paths.is_empty() => calls.push(plain([&[CLAIMS_STUCK][..], &p.data].concat())),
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
                    claim_run::open(h, m, &[0; 32], who, &opening(&env.world, of, s)?, 0, |_| None).map_err(|e| format!("the opening of the claims: {e:?}"))?;
                    let n = leg.run(h, m, at, begin, verifier, u64::from(LEG_UNITS)).map_err(|e| format!("claim {i}: {e:?}"))?;
                    calls.extend((0..n).map(|_| plain([&[CLAIMS_NOTES_GO][..], &LEG_UNITS.to_le_bytes()].concat())));
                }
                _ => return Err(format!("claim {i}: one that L1 is not shown here")),
            }
        }
        Ok((Shown { space: s.space, opening: opening(&env.world, of, s)?, calls, checks }, over))
    }

    /// The account of `payer` for `vault` after the opening and after each call, by the program's own code. A signature has to be good. That the proofs of `checks` are is
    /// the verifier's program's to say, and is taken here.
    pub fn states(&self, payer: &Address, vault: &Address) -> Result<Vec<Vec<u64>>, String> {
        let mut all = Vec::new();
        self.replay(payer, vault, self.calls.len(), |_, _, w| all.push(w.to_vec()))?;
        Ok(all)
    }

    /// Validate the complete script before sending anything. Repeated writes may
    /// leave identical bytes, so resume after the *last* match, with its proof count.
    pub(crate) fn resume(&self, payer: &Address, vault: &Address, held: Option<&[u8]>) -> Result<Option<(usize, usize)>, String> {
        let mut at = None;
        self.replay(payer, vault, self.calls.len(), |n, spent, w| {
            if held.is_some_and(|b| b == bytes(w)) {
                at = Some((n, spent));
            }
        })?;
        Ok(at)
    }

    /// Only a failed submission needs the exact account before its transaction.
    pub(crate) fn after(&self, payer: &Address, vault: &Address, n: usize) -> Result<Vec<u64>, String> {
        self.replay(payer, vault, n, |_, _, _| {})
    }

    fn replay(&self, payer: &Address, vault: &Address, n: usize, mut see: impl FnMut(usize, usize, &[u64])) -> Result<Vec<u64>, String> {
        let mut w = vec![0u64; self.space / 8];
        {
            let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
            claim_run::open(h, m, payer, vault, &self.opening, 0, |_| None).map_err(|e| format!("the opening of the claims: {e:?}"))?;
        }
        see(0, 0, &w);
        let mut checks = self.checks.iter();
        for (i, call) in self.calls.get(..n).ok_or("more calls than the script has")?.iter().enumerate() {
            let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
            let next = matches!(call.data.first(), Some(&CLAIMS_SPENT)).then(|| checks.next()).flatten();
            run(h, m, call, next).map_err(|e| format!("call {i} of the claims: {e:?}"))?;
            see(i + 1, self.checks.len() - checks.len(), &w);
        }
        Ok(w)
    }

    /// The account when all is shown, for whoever checks as L1 does and pays for nothing.
    pub fn whole(&self, vault: &Address) -> Result<Vec<u64>, String> {
        self.after(&[0; 32], vault, self.calls.len())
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

    fn read(mut r: Fields<'_>) -> Option<Self> {
        const MOST: usize = 1 << 16;
        let (space, opening) = (usize::try_from(u64::from_le_bytes(r.fixed()?)).ok()?, r.vec(MOST)?);
        let mut s = Shown { space: Some(space).filter(|n| n % 8 == 0 && *n <= 10 << 20)?, opening, calls: vec![], checks: vec![] };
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
        matches!(r, Fields::Binary([]) | Fields::Hex([])).then_some(s)
    }
}

/// Make `call` as the program does, with the finished check `beside` of the proof that it takes.
fn run(h: &mut Head, m: &mut [u8], call: &Call, beside: Option<&SlabCheck>) -> Result<(), Refused> {
    let (op, data) = call.data.split_first().ok_or(Refused::Shape)?;
    let by = |k: &Address, m: &[u8]| call.signed.iter().any(|s| s.0 == *k && s.2 == m && signed_by(k, m, &s.1));
    let word = |b: &[u8]| Some(u32::from_le_bytes(b.get(..4)?.try_into().ok()?));
    match *op {
        CLAIMS_STUCK => stuck::stuck(h, m, data),
        CLAIMS_WRITE => claim_run::write(h, m, word(data).ok_or(Refused::Shape)? as usize, &data[4..]),
        CLAIMS_LEG => claim_run::leg(h, data.get(1..).ok_or(Refused::Shape)?, by),
        CLAIMS_CONSENT => claim_run::consent(h, data.get(1..).ok_or(Refused::Shape)?, by),
        CLAIMS_NOTES => shielded::begin(h, m, data),
        CLAIMS_NOTES_GO => shielded::go(h, m, u64::from(word(data).ok_or(Refused::Shape)?)).map(|_| ()),
        CLAIMS_POOL => shielded::pool(h, data),
        CLAIMS_SPENT => {
            let c = beside.ok_or(Refused::Signature)?;
            shielded::spent(h, m, &HostKeccak256, &c.verifier, &checked_stage(&c.proof), *data.first().ok_or(Refused::Shape)?)
        }
        _ => Err(Refused::Shape),
    }
}

/// Compute units to ask for `call` where it is one of several in a transaction, over what it takes.
pub fn units(call: &Call) -> u32 {
    match call.data[0] {
        CLAIMS_NOTES_GO => LEG_UNITS + 40_000,
        CLAIMS_STUCK => 440_000,
        CLAIMS_WRITE => 12_000,
        CLAIMS_POOL => 120_000,
        // Digests of a key, a statement of some 90 words, and the op read again.
        _ => 200_000,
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
    shown.calls.push(Call::default());
    assert!(shown.resume(&payer, &vault, Some(bytes(&all[1]))).is_err());
    assert!(shown.resume(&payer, &vault, None).is_err());
}

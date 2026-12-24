// SPDX-License-Identifier: AGPL-3.0-or-later
//! What shows L1 the claims that a batch's proof leaves.
//!
//! A vault that settles by proofs takes nobody's word for a claim: its program establishes each ([`claim_run`]), in an account that `CHECK_SETTLE` reads beside the
//! check of the proof. An action that would leave a claim L1 cannot establish is refused before it is in a batch ([`crate::book::Env::shows`]), so four kinds are left:
//!
//! * what somebody put into L1's queue and the ledger could not take in: a message, or an account whose place is taken. Anybody can put such an entry there, no batch may leave
//!   it out, and the claim that it does not stay is one call of the L1 program;
//! * a leg of an account under an Ed25519 key, by its signature;
//! * a leg of the account of private notes and of the pool that it trades with ([`claim_run::shielded`]). The program carries the account's rule out itself, in some tens of
//!   calls, and the owners' proofs are checked beside it, each in an account of the verifier's program that the account's key names ([`SlabCheck`]);
//! * a leg of a ledger inside this one ([`crate::below`]), by a check that the vault's program makes of that ledger's own proof, and an account of the claims that it leaves, which are of these
//!   kinds again ([`ChildCheck`]).

use dsig_solana_wire::bridge_vault::{CLAIMS_CHILD, CLAIMS_CONSENT, CLAIMS_LEG, CLAIMS_NOTES, CLAIMS_NOTES_GO, CLAIMS_POOL, CLAIMS_SPENT, CLAIMS_STUCK, CLAIMS_WRITE};
use dsig_solana_wire::claim_run::{self, Head, Refused, shielded, stuck};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::prover::ProvedSlab;
use dsig_solana_wire::semvm::machine;
use panzk_zkvm::solana_squared::evidence::{Address, Proof, StepChain};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::shielded_amm::checked_stage;
use panzk_zkvm::solana_squared::step::child;
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::l1_claims::{Script, Show, Signed, opening, script};
use serde::{Deserialize, Serialize};

use crate::book::Env;
use crate::wire::{BinReader, BinWriter};

/// Bytes written in one call, and the compute units of one that carries a leg on.
const PIECE: usize = 3_400;
const LEG_UNITS: u32 = 1_300_000;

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

/// The proof of a batch of a ledger inside this one, which the vault's program checks in an account of its own, and what shows the claims that it leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChildCheck {
    /// The digest of the proof's key, and what stands for that ledger where a vault's address would.
    pub under: [u8; 32],
    pub name: Address,
    /// The words of its statement, as the check has them when it is finished.
    pub said: Vec<u64>,
    pub proof: Vec<u64>,
    pub claims: Option<Box<Shown>>,
}

/// The data of `CLAIMS_OPEN` and the calls after it, in the claims' order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(into = "String", try_from = "String")]
pub struct Shown {
    /// Bytes of the account.
    pub space: usize,
    pub opening: Vec<u8>,
    pub calls: Vec<Call>,
    /// By the order of the calls that take them.
    pub checks: Vec<SlabCheck>,
    pub children: Vec<ChildCheck>,
}

impl From<Shown> for String {
    fn from(s: Shown) -> String {
        hex::encode(s.to_bytes())
    }
}

impl TryFrom<String> for Shown {
    type Error = String;
    fn try_from(s: String) -> Result<Self, String> {
        hex::decode(s).ok().and_then(|b| Shown::from_bytes(&b)).ok_or_else(|| "not what shows a batch's claims".into())
    }
}

/// An account's words as bytes.
fn slice(w: &mut [u64]) -> &mut [u8] {
    // SAFETY: words are bytes.
    unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), 8 * w.len()) }
}

impl Shown {
    /// For the claims of a batch of `env`'s ledger, given their proofs; `None` where it leaves none.
    pub fn of(env: &Env, claims: &[Claim], proofs: &[Proof]) -> Result<Option<Self>, String> {
        if claims.is_empty() {
            return Ok(None);
        }
        let s = script(&env.world, &env.of, claims, proofs, &Default::default())?;
        Self::made(env, &env.of, &env.instance, &s).map(Some)
    }

    /// Of the script `s` for the ledger `of`, which `who` stands for: the vault, or a ledger below.
    fn made(env: &Env, of: &StepChain, who: &Address, s: &Script) -> Result<Self, String> {
        let (mut calls, mut checks, mut children) = (Vec::new(), Vec::new(), Vec::new());
        let plain = |data| Call { data, signed: vec![] };
        for (i, show) in s.shows.iter().enumerate() {
            match show {
                Show::Stuck(p) if p.message.is_empty() && p.accounts.is_empty() && p.paths.is_empty() => calls.push(plain([&[CLAIMS_STUCK][..], &p.data].concat())),
                Show::Call { op: CLAIMS_POOL, data, .. } => calls.push(plain([&[CLAIMS_POOL][..], data].concat())),
                Show::Call { op: op @ (CLAIMS_LEG | CLAIMS_CONSENT), data, signed } => calls.push(Call { data: [&[*op, 0][..], data].concat(), signed: signed.clone() }),
                Show::Notes { verifier, begin, leg } => {
                    let at = claim_run::data_at(s.stack, s.heap);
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
                Show::Child(b) => {
                    env.know_key()?;
                    for (k, piece) in b.told.chunks(PIECE).enumerate() {
                        calls.push(plain([&[CLAIMS_WRITE][..], &((k * PIECE) as u32).to_le_bytes(), piece].concat()));
                    }
                    calls.push(plain([&[CLAIMS_CHILD][..], &(b.told.len() as u32).to_le_bytes()].concat()));
                    let (check, name) = (env.world.l1_keys.check(&b.under, &b.proof).map_err(|e| format!("claim {i}: {e}"))?, child::stands_for(&b.child));
                    let claims = b.claims.as_ref().map(|c| Self::made(env, &b.child, &name, c).map(Box::new)).transpose()?;
                    children.push(ChildCheck { under: b.under, name, said: check[machine::c::LEN..].to_vec(), proof: b.proof.clone(), claims });
                }
                _ => return Err(format!("claim {i}: one that L1 is not shown here")),
            }
        }
        Ok(Shown { space: s.space, opening: opening(&env.world, of, s)?, calls, checks, children })
    }

    /// The account of `payer` for `vault` after the opening and after each call, by the program's own code. A signature has to be good. That the proofs of `checks` are is
    /// the verifier's program's to say, and is taken here.
    pub fn states(&self, payer: &Address, vault: &Address) -> Result<Vec<Vec<u64>>, String> {
        let mut all = Vec::new();
        self.each(payer, vault, |w| all.push(w.to_vec()))?;
        Ok(all)
    }

    fn each(&self, payer: &Address, vault: &Address, mut see: impl FnMut(&[u64])) -> Result<(), String> {
        let mut w = vec![0u64; self.space / 8];
        {
            let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
            claim_run::open(h, m, payer, vault, &self.opening, 0, |_| None).map_err(|e| format!("the opening of the claims: {e:?}"))?;
        }
        see(&w);
        let (mut checks, mut children) = (self.checks.iter(), self.children.iter());
        for (i, call) in self.calls.iter().enumerate() {
            let (h, m) = claim_run::split(slice(&mut w)).ok_or("the size of an account of claims")?;
            let next = matches!(call.data.first(), Some(&CLAIMS_SPENT)).then(|| checks.next()).flatten();
            let below = matches!(call.data.first(), Some(&CLAIMS_CHILD)).then(|| children.next()).flatten();
            if let Some(c) = below {
                c.run(h, m, call).map_err(|e| format!("call {i} of the claims: {e}"))?;
                see(&w);
                continue;
            }
            run(h, m, call, next).map_err(|e| format!("call {i} of the claims: {e:?}"))?;
            see(&w);
        }
        Ok(())
    }

    /// The account when all is shown, for whoever checks as L1 does and pays for nothing.
    pub fn whole(&self, vault: &Address) -> Result<Vec<u64>, String> {
        let mut last = Vec::new();
        self.each(&[0; 32], vault, |w| {
            last.clear();
            last.extend_from_slice(w);
        })?;
        Ok(last)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.space as u64);
        w.bytes(&self.opening);
        w.u32(self.calls.len() as u32);
        for c in &self.calls {
            w.bytes(&c.data);
            w.u32(c.signed.len() as u32);
            for (k, s, m) in &c.signed {
                w.fixed(k);
                w.fixed(s);
                w.bytes(m);
            }
        }
        w.u32(self.checks.len() as u32);
        for SlabCheck { verifier, proof: p } in &self.checks {
            w.fixed(verifier);
            w.fixed(&p.vk_digest);
            w.fixed(&p.statements_root);
            w.u8(p.security_tier);
            w.bytes(&p.proof_bytes);
        }
        w.u32(self.children.len() as u32);
        for c in &self.children {
            w.fixed(&c.under);
            w.fixed(&c.name);
            w.u64_slice(&c.said);
            w.u64_slice(&c.proof);
            w.opt(c.claims.as_ref(), |w, s| w.bytes(&s.to_bytes()));
        }
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        Self::read(b, crate::below::MOST_PROOFS)
    }

    /// `deep` ledgers may be inside this one.
    fn read(b: &[u8], deep: usize) -> Option<Self> {
        const MOST: usize = 1 << 16;
        let mut r = BinReader::new(b);
        let (space, opening) = (r.u64()? as usize, r.vec(MOST)?);
        let mut s = Shown { space: Some(space).filter(|n| n % 8 == 0 && *n <= 10 << 20)?, opening, calls: vec![], checks: vec![], children: vec![] };
        for _ in 0..r.u32()? {
            let mut c = Call { data: r.vec(MOST)?, signed: vec![] };
            for _ in 0..r.u32()? {
                c.signed.push((r.fixed()?, r.fixed()?, r.vec(MOST)?));
            }
            s.calls.push(c);
        }
        for _ in 0..r.u32()? {
            let (verifier, vk_digest, statements_root, security_tier) = (r.fixed()?, r.fixed()?, r.fixed()?, r.u8()?);
            s.checks.push(SlabCheck { verifier, proof: ProvedSlab { proof_bytes: r.vec(4 << 20)?, vk_digest, statements_root, batch_count: 1, security_tier } });
        }
        for _ in 0..r.u32()? {
            let (under, name, said, proof) = (r.fixed()?, r.fixed()?, r.u64_vec(machine::STATEMENT_WORDS)?, r.u64_vec(1 << 20)?);
            let claims = r.opt(|r| Self::read(r.slice(64 << 20)?, deep.checked_sub(1)?).map(Box::new))?;
            s.children.push(ChildCheck { under, name, said, proof, claims });
        }
        r.is_empty().then_some(s)
    }
}

impl ChildCheck {
    /// Make `call` as the program does, beside the finished check of this proof and the account of what it leaves.
    fn run(&self, h: &mut Head, m: &mut [u8], call: &Call) -> Result<(), String> {
        let said = <&[u64; machine::STATEMENT_WORDS]>::try_from(&self.said[..]).map_err(|_| "a statement of another length")?;
        let told = call.data.get(1..5).ok_or("a call without its data")?;
        let below = self.claims.as_ref().map(|s| s.whole(&self.name)).transpose()?;
        let below = below.as_ref().map(|w| claim_run::head(bytes(w)).ok_or("the size of an account of claims")).transpose()?;
        let told = u32::from_le_bytes(told.try_into().expect("4 bytes")) as usize;
        claim_run::child::leg(h, m, told, &claim_run::child::finished(&self.under, said), below).map_err(|e| format!("{e:?}"))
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
        // Some hundred and fifty blocks where a batch takes in and pays as much as one may.
        CLAIMS_CHILD => 1_200_000,
        // Digests of a key, a statement of some 90 words, and the op read again.
        _ => 200_000,
    }
}

/// The bytes of an account that [`Shown::states`] tells of.
pub fn bytes(state: &[u64]) -> &[u8] {
    machine::bytes(state)
}

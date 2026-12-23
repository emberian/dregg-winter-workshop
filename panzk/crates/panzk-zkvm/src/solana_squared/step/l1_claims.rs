// SPDX-License-Identifier: AGPL-3.0-or-later
//! What L1 is given to establish a batch's claims itself ([`dsig_solana_wire::claim_run`]).
//!
//! A receiver off chain checks a claim by its proof ([`super::claims::discharge`]). L1 finds the claim out from what the proof is
//! of: a key's signature, the program of a key's circuit, a transaction with its accounts as they were. [`script`] takes that from
//! the proofs in a bundle, call by call and in the claims' order, and [`rehearse`] runs the L1 code on it here. Both refuse a claim
//! L1 has no way to establish: a leg under a post-quantum wallet or a gate, and a transaction of a program that invokes another.
//!
//! A treasury's leg is shown by the wires of its circuit, which its hiding proof does not have ([`Wires`]); that its circuit is
//! admitted for its floor, by a check L1 has made of the certificate ([`Show::Admitted`], [`super::l1_floor`]).

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::{CLAIMS_CONSENT, CLAIMS_FLOOR, CLAIMS_LEG};
use dsig_solana_wire::claim_run::{self as l1, HEAD, IMAGE_HEAD, MAX_IMAGES, MESSAGE, Prog, RECORD, Tx};
use dsig_solana_wire::crossing;
use dsig_solana_wire::semvm::machine;
use dsig_solana_wire::vault_floor::{Circuit, Terms};

use super::super::evidence::{Address, Chain, Proof, SolanaProof, StepChain, VkDesc, World, message_accounts};
use super::super::{Digest, solana_key};
use super::claims::{Claim, EvItem, consent_digest, leg_usage_of};
use super::{Root, StepError, step_book, wide};
use crate::sbpf_zk_exec::cpi::derive_address;
use crate::sem_vm::SemVmStatement;
use crate::vk_refine::{CanonProg, CircuitDesc, VkError, Witness};

/// An Ed25519 signature: whose, and of what.
pub type Signed = (Address, [u8; 64], Vec<u8>);

/// One claim's evidence.
#[derive(Clone, Debug)]
pub enum Show {
    /// One call: its opcode and data, before which the index of the signatures' instruction goes unless there is none.
    Call { op: u8, data: Vec<u8>, signed: Vec<Signed> },
    /// A transaction: its message and its accounts as they were, and the data of `CLAIMS_BEGIN`.
    Transaction { message: Vec<u8>, accounts: Vec<u8>, begin: Vec<u8>, signed: Vec<Signed>, ordered: bool },
    /// That the circuit `circuit` is admitted for the floor `floor`: the long numerals to make first, ascending, and the data of
    /// `CLAIMS_ADMITTED`, which is called beside a finished check of a certificate of the statement about the two.
    Admitted { floor: Digest, circuit: Digest, numerals: Vec<u64>, data: Vec<u8> },
}

/// The wires of treasuries' updates, by their claims' places.
pub type Wires = BTreeMap<usize, Witness>;

/// A script and the memory its account needs.
#[derive(Clone, Debug)]
pub struct Script {
    pub shows: Vec<Show>,
    pub stack: usize,
    pub heap: usize,
    /// Bytes of the account.
    pub space: usize,
}

fn words(l: &[Root]) -> Vec<u8> {
    l.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The words each program of `chain` is sealed as, in its order. The payload of a sealed account has four bytes of `0xFF` before them.
pub fn programs(chain: &Chain) -> Vec<Vec<u64>> {
    let of = |(k, p): &(Address, crate::sbpf_zk_exec::cpi::Program)| l1::program_words(k, p.version.as_u64(), p.entry, &p.code, &p.rodata);
    chain.programs.deployed.iter().map(of).collect()
}

/// The data that opens an account of claims for the ledger `of`.
pub fn opening(world: &World, of: &StepChain, s: &Script) -> Result<Vec<u8>, String> {
    let mut d = [(s.stack as u32).to_le_bytes(), (s.heap as u32).to_le_bytes()].concat();
    d.extend(step_book().book_digest());
    match &of.solana {
        None => d.push(0),
        Some(c) => {
            let c = world.chains.get(c).ok_or("a Solana configuration this world does not know")?;
            let assets: Vec<u8> = c.assets.iter().flat_map(|(k, a)| [&k[..], &a.to_le_bytes()].concat()).collect();
            let bridged: Vec<u8> = c.bridged.iter().flat_map(|a| a.to_le_bytes()).collect();
            d.push(1);
            for l in [assets, bridged] {
                d.extend((l.len() as u32).to_le_bytes());
                d.extend(l);
            }
            d.extend(c.programs.token);
            d.push(c.profile.id());
        }
    }
    match &of.floors {
        None => d.push(0),
        Some(c) => {
            d.push(1);
            d.extend(world.checkers.get(c).ok_or("a checker of floors this world does not know")?.to_bytes());
        }
    }
    Ok(d)
}

/// The kind of a key and who signs for it, as L1 has them; and for a program the digests of it and its circuit.
fn holder(desc: &VkDesc) -> Result<(u8, Address, Vec<u8>), String> {
    match desc {
        VkDesc::Signer(pk) => Ok((0, *pk, Vec::new())),
        VkDesc::Program { prog, circuit, owner } => Ok((1, *owner, [&prog[..], circuit].concat())),
        VkDesc::Vault { floor, circuit, owner } => Ok((2, *owner, [&floor[..], circuit].concat())),
        _ => Err("a key L1 does not read".into()),
    }
}

fn transaction(chain: &Chain, claim: (&Root, u64, &[EvItem]), p: &SolanaProof) -> Result<(Show, usize, usize), String> {
    let (_, slot, items) = claim;
    let mut accounts = Vec::new();
    let mut calls = Vec::new();
    for i in items {
        match i {
            EvItem::Write { key, .. } => {
                let was = p.before.iter().find(|a| solana_key(&a.pubkey) == wide(key));
                let mark = was.and_then(|a| p.aside.marks.get(&a.pubkey)).map_or(0, |m| m + 1);
                // One that came down may be given to the bridge, which writes before its data.
                let room = if mark == 0 { 0 } else { crossing::SEALED };
                let (len, cap) = was.map_or((0, 0), |a| (a.data.len(), (a.data.len() + room).next_multiple_of(8)));
                let head = [was.is_some() as u64, was.map_or(0, |a| a.lamports)].map(u64::to_le_bytes).concat();
                accounts.extend([&head[..], &was.map_or([0; 32], |a| a.owner), &(len as u64).to_le_bytes(), &(cap as u64).to_le_bytes(), &mark.to_le_bytes()].concat());
                accounts.extend(was.map_or(&[][..], |a| &a.data));
                accounts.resize(accounts.len() + cap - len, 0);
            }
            EvItem::Call { key, commitment, moves } => {
                if moves.asset != 0 {
                    return Err("a leg of tokens beside writes".into());
                }
                calls.extend([words(&[*key, *commitment]), moves.lamports.to_le_bytes().to_vec()].concat());
            }
            EvItem::Exit(_) | EvItem::Posted => {}
        }
    }
    // The longest input of an instruction, its accounts at their present size.
    let keys = message_accounts(&p.message)?;
    let size = |k: &Address| p.before.iter().find(|a| a.pubkey == *k).map_or(0, |a| a.data.len().next_multiple_of(8));
    let ran = chain.programs.deployed.iter().any(|d| keys.contains(&d.0));
    let input = if ran { 1_400 + keys.iter().map(|k| 96 + 10_240 + size(k)).sum::<usize>() } else { 0 };
    let begin = [&(p.message.len() as u16).to_le_bytes()[..], &(accounts.len() as u32).to_le_bytes(), &slot.to_le_bytes(), &calls].concat();
    let signed = keys.iter().zip(&p.signatures).map(|(k, s)| (*k, *s, p.message.clone())).collect();
    let data = accounts.len();
    debug_assert!(data >= IMAGE_HEAD * items.iter().filter(|i| matches!(i, EvItem::Write { .. })).count().min(MAX_IMAGES));
    Ok((Show::Transaction { message: p.message.clone(), accounts, begin, signed, ordered: items.first() == Some(&EvItem::Posted) }, data, input))
}

/// What shows L1 the claims `claims` of a batch of `of`, given their proofs, and the wires of the treasuries' updates that their counts
/// before and after leave open.
pub fn script(world: &World, of: &StepChain, claims: &[Claim], proofs: &[Proof], wires: &Wires) -> Result<Script, String> {
    if claims.len() != proofs.len() {
        return Err(format!("{} proofs of {} claims", proofs.len(), claims.len()));
    }
    let inst = of.instance();
    let (mut shows, mut most) = (Vec::new(), 0);
    for (i, (c, p)) in claims.iter().zip(proofs).enumerate() {
        let no = |e: String| format!("claim {i}: {e}");
        shows.push(match (c, p) {
            (Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. }, Proof::Signed { .. } | Proof::Program(_) | Proof::Vault(_)) => {
                let usage = leg_usage_of(&inst, c).ok_or_else(|| no("an account the ledger does not keep".into()))?;
                let moved = [moves.lamports as u64, moves.asset, moves.amount as u64, *nonce, *slot].map(u64::to_le_bytes).concat();
                let front = [words(&[*tx, *key, *commitment]), moved].concat();
                let (kind, pk, signature, rest) = match p {
                    Proof::Signed { desc: VkDesc::Signer(pk), signature } => (0, *pk, *signature, words(&[*before])),
                    Proof::Program(q) => {
                        let registry = world.registry.as_ref().ok_or_else(|| no("no registry of circuits".into()))?.borrow();
                        let a = registry.key(&q.prog, &q.circuit).ok_or_else(|| no("a circuit not admitted for the program".into()))?;
                        let states = [q.before, q.after].map(u64::to_le_bytes).concat();
                        (1, q.owner, q.signature, [&q.circuit[..], &states, &a.prog.code()].concat())
                    }
                    Proof::Vault(q) => {
                        let registry = world.floors.as_ref().ok_or_else(|| no("no registry of floors".into()))?.borrow();
                        let c = &registry.key(&q.floor, &q.circuit).ok_or_else(|| no("a circuit not admitted for the floor".into()))?.desc;
                        let w = match wires.get(&i) {
                            Some(w) => w.clone(),
                            None => c.solve(q.before, q.after).map_err(|e| no(format!("the wires of an update: {e:?}")))?,
                        };
                        c.check(q.before, q.after, &w).map_err(|e| no(format!("{e:?}")))?;
                        let (code, states) = (c.code(), [q.before, q.after].map(u64::to_le_bytes).concat());
                        let len = u16::try_from(code.len()).map_err(|_| no("a circuit too long for a call".into()))?.to_le_bytes();
                        let wires = c.wires_of(&w).map_err(|e| no(format!("{e:?}")))?;
                        (2, q.owner, q.signature, [&q.floor[..], &states, &len, &code, &wires].concat())
                    }
                    _ => return Err(no("a signature of a key that is no signer's".into())),
                };
                Show::Call { op: CLAIMS_LEG, data: [&[kind][..], &pk, &front, &rest].concat(), signed: vec![(pk, signature, usage.to_vec())] }
            }
            (Claim::Consent { key, next, nonce, .. }, Proof::Signed { desc, signature }) => {
                let (kind, pk, of) = holder(desc).map_err(no)?;
                let data = [&[kind][..], &pk, &words(&[*key, *next]), &nonce.to_le_bytes(), &of].concat();
                Show::Call { op: CLAIMS_CONSENT, data, signed: vec![(pk, *signature, consent_digest(&inst, key, next, *nonce).to_vec())] }
            }
            (Claim::Floor { .. }, Proof::Floor { desc: VkDesc::Vault { floor, circuit, owner }, .. }) => {
                if of.floors.is_none() {
                    return Err(no("a treasury's floor in an instance that names no checker of them".into()));
                }
                let registry = world.floors.as_ref().ok_or_else(|| no("no registry of floors".into()))?.borrow();
                let a = registry.key(floor, circuit).ok_or_else(|| no("a circuit not admitted for the floor".into()))?;
                let code = a.desc.code();
                let numerals = Terms::long(a.spec.unit, a.spec.count, &Circuit::read(&code).map_err(|e| no(format!("{e:?}")))?);
                let data = [&owner[..], &a.spec.unit.to_le_bytes(), &a.spec.count.to_le_bytes(), &code].concat();
                Show::Admitted { floor: *floor, circuit: *circuit, numerals, data }
            }
            (Claim::Floor { .. }, Proof::Floor { desc, .. }) => {
                let (_, owner, of) = holder(desc).map_err(no)?;
                Show::Call { op: CLAIMS_FLOOR, data: [&of[..], &owner].concat(), signed: Vec::new() }
            }
            (Claim::Evidence { tx, slot, items, .. }, Proof::Solana(p)) => {
                let chain = of.solana.as_ref().and_then(|c| world.chains.get(c)).ok_or_else(|| no("a ledger that runs no Solana programs".into()))?;
                let (t, data, input) = transaction(chain, (tx, *slot, items), p).map_err(no)?;
                most = most.max(data + input);
                t
            }
            _ => return Err(no("nothing here shows L1 this claim".into())),
        });
    }
    let (stack, heap) = if most == 0 { (0, 0) } else { (l1::STACK, l1::HEAP) };
    Ok(Script { shows, stack, heap, space: (HEAD + MESSAGE + stack + heap + most).next_multiple_of(8) })
}

/// A check L1 finished under the key with the digest `key`, as its account has it: the statement it is of. For [`rehearse`], where nobody
/// checks a proof.
pub fn finished(key: &Root, st: &SemVmStatement) -> Vec<u64> {
    use machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, c};
    let mut w = vec![0; c::LEN + STATEMENT_WORDS];
    (w[c::MAGIC], w[c::PHASE]) = (CHECK_MAGIC, DONE);
    w[c::KEY..c::PHASE].copy_from_slice(key);
    let s = &mut w[c::LEN..];
    s[4..8].copy_from_slice(&st.pre_root);
    s[11..15].copy_from_slice(&st.settled_root);
    w
}

/// Run the L1 code on `s`: the digest of the claims it establishes, or the first it does not and why. The signatures are checked. `checks`
/// are the finished checks of certificates, by floor and circuit.
pub fn rehearse(world: &World, of: &StepChain, s: &Script, checks: &BTreeMap<(Digest, Digest), Vec<u64>>) -> Result<Root, String> {
    let sealed = of.solana.as_ref().and_then(|c| world.chains.get(c)).map_or(Vec::new(), programs);
    let progs: Vec<Prog<'_>> = sealed.iter().map(|w| Prog::read(w).ok_or("a program L1 does not run")).collect::<Result<_, _>>()?;
    let records = progs
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let mut b = vec![0u64; RECORD / 8];
            let r = l1::record_mut(bytes_mut(&mut b)).expect("a record's size");
            r.begin([i as u64 + 1, 0, 0, 0], p);
            r.hash(p, u64::MAX).map_err(|e| format!("a program: {e:?}"))?;
            Ok(r.hashed().expect("hashed"))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut account = vec![0u64; s.space / 8];
    let (h, m) = l1::split(bytes_mut(&mut account)).ok_or("the account's size")?;
    let vault: Address = of.id[..32].try_into().expect("32 bytes");
    l1::open(h, m, &[0; 32], &vault, &opening(world, of, s)?, records.len(), |i| records.get(i).copied()).map_err(|e| format!("the opening: {e:?}"))?;
    for (i, show) in s.shows.iter().enumerate() {
        let signed: &[Signed] = match show {
            Show::Call { signed, .. } | Show::Transaction { signed, .. } => signed,
            Show::Admitted { .. } => &[],
        };
        let by = |k: &Address, m: &[u8]| signed.iter().any(|s| s.0 == *k && s.2 == m && super::super::operator::signed_by(k, m, &s.1));
        let r = match show {
            Show::Call { op: CLAIMS_LEG, data, .. } => l1::leg(h, data, by),
            Show::Call { op: CLAIMS_CONSENT, data, .. } => l1::consent(h, data, by),
            Show::Call { data, .. } => l1::floor(h, data),
            Show::Admitted { floor, circuit, numerals, data } => numerals
                .iter()
                .try_for_each(|n| {
                    while !l1::numeral(h, *n, 1_300_000)? {}
                    Ok(())
                })
                .and_then(|()| l1::admitted(h, data, checks.get(&(*floor, *circuit)).map_or(&[], |c| c))),
            Show::Transaction { message, accounts, begin, ordered, .. } => l1::write(h, m, 0, message)
                .and_then(|()| l1::write(h, m, l1::data_at(s.stack, s.heap), accounts))
                .and_then(|()| l1::begin(h, m, begin, (!ordered).then_some(by)))
                .and_then(|()| {
                    loop {
                        let mut tx = Tx::of(h, m, |seed, bump, program| derive_address(&[seed.to_vec(), vec![bump]], program));
                        let p = tx.wants();
                        if tx.go(p.map(|i| &progs[i]), 1_300_000)? {
                            return Ok(());
                        }
                    }
                }),
        };
        r.map_err(|e| format!("claim {i}: {e:?}"))?;
    }
    Ok(h.claims)
}

fn bytes_mut(w: &mut [u64]) -> &mut [u8] {
    // SAFETY: words are bytes.
    unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), 8 * w.len()) }
}

/// The digest a batch's proof has of `claims`.
pub fn digest(of: &StepChain, claims: &[Claim]) -> Result<Root, StepError> {
    let of = of.instance();
    let l = claims.iter().map(|c| c.digest(&of)).collect::<Option<Vec<_>>>().ok_or(StepError::Shape("a claim of no account"))?;
    Ok(super::chain(&l))
}

/// The message of an Ed25519 key's holder that sends its account's lamports to `to` when the vault is frozen.
pub fn escape_message(vault: &Address, key: &Root, to: &Address) -> Digest {
    wide(&dsig_solana_wire::wind_out::consent(vault, key, to))
}

/// What the data of an escape has after the index of the signature, for an account whose floor is the program `prog` and whose settled state is
/// `state` ([`dsig_solana_wire::wind_out::RUNS`]). Its owner signs [`escape_message`].
pub fn escape_by_run(circuit: &Digest, state: u64, prog: &CanonProg) -> Vec<u8> {
    [&circuit[..], &state.to_le_bytes(), &prog.code()].concat()
}

/// An update of a treasury in a frozen vault: from the count `settled` of the settled state and the lamports `paid` it was paid since, it
/// releases `lamports` by the wires `w` ([`dsig_solana_wire::wind_out::TREASURY`]).
pub struct LastUpdate<'a> {
    pub floor: &'a Digest,
    pub circuit: &'a CircuitDesc,
    pub settled: u64,
    pub paid: u64,
    pub lamports: u64,
}

impl LastUpdate<'_> {
    /// What the data of the escape has after the index of the signature.
    pub fn data(&self, w: &Witness) -> Result<Vec<u8>, VkError> {
        let code = self.circuit.code();
        let len = u16::try_from(code.len()).map_err(|_| VkError::CircuitSize)?.to_le_bytes();
        Ok([&self.floor[..], &self.settled.to_le_bytes(), &self.lamports.to_le_bytes(), &len, &code, &self.circuit.wires_of(w)?].concat())
    }

    /// The message of the treasury's owner that has `to` paid by it.
    pub fn message(&self, vault: &Address, key: &Root, to: &Address) -> Digest {
        let from = self.settled + self.paid;
        wide(&dsig_solana_wire::wind_out::release(vault, key, to, from, from + self.lamports))
    }
}

#[cfg(test)]
mod tests {
    use dsig_binfield::BinZkProfile;
    use dsig_field::rng::XofRng;
    use ed25519_dalek::{Signer as _, SigningKey};

    use super::super::super::evidence::{INSTRUCTION_UNITS, Instruction, message, step_account, walk};
    use super::super::claims::message_tx;
    use super::*;
    use crate::sbpf_zk_exec::cpi::{Program, Programs, Reserved, execute};
    use crate::sbpf_zk_exec::{SbpfVersion, sbpf_raw as op, syscall_number as number};
    use crate::solana_slot::account_proof::AccountInfoSnapshot;

    const RUNNER: Address = [0x51; 32];
    const CELL: Address = [0xD5; 32];
    /// Where the account's data is in the input: after the count, and the account's 88 bytes.
    const DATA: i16 = 96;

    /// A program that loads eight registers from its account, does `n` things to them and to the memory, and stores them back.
    fn program(version: SbpfVersion, rng: &mut XofRng, n: usize) -> Program {
        let v3 = version == SbpfVersion::V3;
        let regs = [0u8, 2, 3, 4, 5, 7, 8, 9];
        let mut c = vec![op(0xbf, 6, 1, 0, 0)];
        c.extend(regs.iter().enumerate().map(|(i, r)| op(0x79, *r, 6, DATA + 8 * i as i16, 0)));
        for _ in 0..n {
            let w = rng.next_u64();
            let (dst, src) = (regs[(w & 7) as usize], regs[(w >> 3 & 7) as usize]);
            let imm = match w >> 6 & 3 { 0 => 0, 1 => -1, 2 => (w >> 40) as i32 & 63, _ => (w >> 32) as i32 };
            let slot = (w >> 12 & 63) as i16;
            match w >> 8 & 15 {
                // Arithmetic, of 64 bits and of 32, with a register or not; division by zero among it.
                0..=6 => {
                    let k = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12][(w >> 18) as usize % 13];
                    let reg = if k == 8 { 0 } else { (w >> 24 & 1) as u8 * 8 };
                    c.push(op(k << 4 | reg | if w >> 25 & 1 == 1 { 7 } else { 4 }, dst, src, 0, imm));
                }
                7 => c.push(op(if w >> 25 & 1 == 1 { 0xd4 } else { 0xdc }, dst, 0, 0, [16, 32, 64][(w >> 26) as usize % 3])),
                // A jump over the next instruction, on every condition.
                8..=10 => {
                    let k = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13][(w >> 18) as usize % 12];
                    let class = if v3 && k != 0 && w >> 25 & 1 == 1 { 6 } else { 5 };
                    c.push(op(k << 4 | if k != 0 { (w >> 24 & 1) as u8 * 8 } else { 0 } | class, dst, src, 1, imm));
                    c.push(op(0x07, dst, 0, 0, 1));
                }
                // The stack, at any alignment and width, and back.
                11..=12 => {
                    let width = [0x60, 0x68, 0x70, 0x78][(w >> 18 & 3) as usize];
                    c.push(op(width | if w >> 20 & 1 == 1 { 3 } else { 2 }, 10, src, -80 + slot, imm));
                    c.push(op(width | 1, dst, 10, -80 + (w >> 26 & 63) as i16, 0));
                }
                // Read-only data, and a wide constant.
                13 => {
                    let at = (if v3 { 0u64 } else { 1 << 32 }) + slot as u64;
                    c.extend([op(0x18, dst, 0, 0, at as u32 as i32), op(0, 0, 0, 0, (at >> 32) as i32), op(0x79, dst, dst, 0, 0)]);
                }
                // A function of this program.
                14 => c.push(op(0x85, 0, 1, 0, 0)),
                // Memory moved, set and compared by syscalls, between the stack's slots.
                _ => {
                    let k = [number::MEMMOVE, number::MEMSET, number::MEMCMP, number::MEMCPY][(w >> 18 & 3) as usize];
                    c.extend([
                        op(0xbf, 1, 10, 0, 0), op(0x07, 1, 0, 0, -160 + slot as i32),
                        op(0xbf, 2, 10, 0, 0), op(0x07, 2, 0, 0, -80 + (w >> 26 & 63) as i32 - 24),
                        op(0xb7, 3, 0, 0, (w >> 34 & 31) as i32),
                        op(0xbf, 4, 10, 0, 0), op(0x07, 4, 0, 0, -8),
                        op(0x85, 0, 0, 0, k as i32), op(0x79, 5, 10, -8, 0),
                    ]);
                }
            }
        }
        c.extend(regs.iter().enumerate().map(|(i, r)| op(0x7b, 6, *r, DATA + 8 * i as i16, 0)));
        c.extend([op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)]);
        // The function: it changes registers its caller keeps and one it does not.
        let f = c.len();
        c.extend([op(0x07, 7, 0, 0, 5), op(0x7b, 10, 2, -16, 0), op(0x79, 0, 10, -16, 0), op(0x07, 0, 0, 0, 3), op(0x95, 0, 0, 0, 0)]);
        for i in 0..f {
            if c[i] as u8 == 0x85 && c[i] >> 12 & 15 == 1 {
                c[i] = op(0x85, 0, 1, 0, (f - i - 1) as i32);
            }
        }
        Program::new(version, c, 0, (0..100u8).map(|i| i.wrapping_mul(37)).collect())
    }

    /// The claim of the message that runs `p` once on `data`, by the executor of the execution book, and what L1 makes of it. Either
    /// is `None` where the run fails.
    fn both(p: Program, data: Vec<u8>) -> (Option<Root>, Option<Root>) {
        let payer = SigningKey::from_bytes(&[7; 32]);
        let id = solana_key(&[9; 32]);
        let programs = Programs { deployed: vec![(RUNNER, p)], token: [1; 32], reserved: Reserved::runtime() };
        let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs, profile: BinZkProfile::Everyday80 };
        let mut world = World::default();
        let of = StepChain { id, profile: BinZkProfile::Everyday80, solana: Some(world.add(chain.clone())), floors: None };
        let pk = payer.verifying_key().to_bytes();
        let image = |pubkey, owner, data| AccountInfoSnapshot { pubkey, lamports: 1_000_000, owner, executable: false, data };
        let before = vec![image(pk, [0; 32], vec![]), image(CELL, RUNNER, data)];
        let m = message(&chain, 0, &pk, &[Instruction { program: RUNNER, accounts: vec![(CELL, false, true)], data: vec![1, 2, 3] }]);
        let mut run = |_: usize, t: &_, i: &_| execute(&chain.programs, t, i, INSTRUCTION_UNITS).map(|o| o.0).map_err(|e| format!("{e:?}"));
        let steps = |after: &[AccountInfoSnapshot]| -> Vec<EvItem> {
            let item = |(b, a): (&AccountInfoSnapshot, &AccountInfoSnapshot)| EvItem::Write {
                key: super::super::short(&solana_key(&b.pubkey)),
                old: Some(step_account(b).unwrap()),
                new: step_account(a).unwrap(),
            };
            before.iter().zip(after).map(item).collect()
        };
        let tx = message_tx(&chain, &m, &[]).unwrap();
        let claim = |items, fee| Claim::Evidence { tx, slot: 4, fee, items };
        let expected = walk(&chain, &m, &before, &Default::default(), &BTreeMap::new(), &mut run).ok().map(|w| digest(&of, &[claim(steps(&w.after), w.fee)]).unwrap());
        // What L1 is given says nothing of the accounts after.
        let mut accounts = Vec::new();
        for a in &before {
            let (n, cap) = (a.data.len() as u64, a.data.len().next_multiple_of(8));
            accounts.extend([&1u64.to_le_bytes()[..], &a.lamports.to_le_bytes(), &a.owner, &n.to_le_bytes(), &(cap as u64).to_le_bytes(), &0u64.to_le_bytes(), &a.data].concat());
            accounts.resize(accounts.len() + cap - a.data.len(), 0);
        }
        let begin = [&(m.len() as u16).to_le_bytes()[..], &(accounts.len() as u32).to_le_bytes(), &4u64.to_le_bytes()].concat();
        let space = (HEAD + MESSAGE + l1::STACK + l1::HEAP + accounts.len() + 24_000).next_multiple_of(8);
        let signed = vec![(pk, payer.sign(&m).to_bytes(), m.clone())];
        let s = Script { shows: vec![Show::Transaction { message: m, accounts, begin, signed, ordered: false }], stack: l1::STACK, heap: l1::HEAP, space };
        (expected, rehearse(&world, &of, &s, &BTreeMap::new()).ok())
    }

    /// L1's interpreter and the execution book's executor end random programs alike, in the three versions a cluster runs: the same
    /// accounts, or both a failure.
    #[test]
    fn l1_runs_bytecode_as_the_book_does() {
        for version in [SbpfVersion::V0, SbpfVersion::V1, SbpfVersion::V3] {
            let (mut ran, mut failed) = (0, 0);
            for seed in 0..600u32 {
                let bound = |what: &[u8]| XofRng::bound([version as u8; 32], b"l1-interpreter", &[&seed.to_le_bytes(), what], &[]);
                let mut rng = bound(b"data");
                let data: Vec<u8> = (0..72).map(|_| rng.next_u64() as u8).collect();
                let of = |n: usize| both(program(version, &mut bound(b"program"), n), data.clone());
                let (book, here) = of(1 + seed as usize % 40);
                if book != here {
                    // A shorter program is a longer one's beginning.
                    let n = (1..).find(|n| { let (book, here) = of(*n); book != here }).expect("the program itself");
                    let code = program(version, &mut bound(b"program"), n).code;
                    panic!("{version:?}, program {seed} parts at step {n}: {:x?}", &code[9..code.len() - 15]);
                }
                if book.is_some() { ran += 1 } else { failed += 1 }
            }
            println!("{version:?}: {ran} programs ended, {failed} failed, alike in both");
            assert!(ran > 200 && failed > 10);
        }
    }

    /// What the runtime does not let a program leave, L1 does not either: another's lamports, lamports from nowhere, data longer than
    /// may be; and what it does.
    #[test]
    fn l1_keeps_the_runtimes_rules() {
        let with = |body: &[u64]| {
            let code = [body, &[op(0xb7, 0, 0, 0, 0), op(0x95, 0, 0, 0, 0)]].concat();
            both(Program::new(SbpfVersion::V0, code, 0, vec![]), vec![5; 72])
        };
        let (book, here) = with(&[op(0x7a, 1, 0, DATA, 77)]);
        assert!(book.is_some() && book == here);
        for (what, body) in [
            ("a lamport more", vec![op(0x79, 2, 1, 80, 0), op(0x07, 2, 0, 0, 1), op(0x7b, 1, 2, 80, 0)]),
            ("a lamport less", vec![op(0x79, 2, 1, 80, 0), op(0x07, 2, 0, 0, -1), op(0x7b, 1, 2, 80, 0)]),
            ("a longer account than an instruction may make", vec![op(0x7a, 1, 0, 88, 72 + 10_241)]),
            ("an owner changed with data left", vec![op(0x7a, 1, 0, 48, 1)]),
            ("an error", vec![op(0xb7, 0, 0, 0, 1), op(0x95, 0, 0, 0, 0)]),
            ("a run without end", vec![op(0x05, 0, 0, -1, 0)]),
            ("a store to the program", vec![op(0x18, 2, 0, 0, 0), op(0, 0, 0, 0, 1), op(0x7a, 2, 0, 0, 0)]),
            ("an invocation", vec![op(0x85, 0, 0, 0, crate::sbpf_zk_exec::cpi::INVOKE_SIGNED_C as i32)]),
        ] {
            assert_eq!(with(&body), (None, None), "{what}");
        }
        // Shorter; and with its owner changed once its data is zero, to the System program, but to no other: a program here has the accounts that came
        // down to it.
        let (book, here) = with(&[op(0x7a, 1, 0, 88, 8)]);
        assert!(book.is_some() && book == here);
        let zero: Vec<u64> = (0..9).map(|i| op(0x7a, 1, 0, DATA + 8 * i, 0)).collect();
        let (book, here) = with(&[&zero[..], &(0..4).map(|i| op(0x7a, 1, 0, 48 + 8 * i, 0)).collect::<Vec<_>>()].concat());
        assert!(book.is_some() && book == here);
        assert_eq!(with(&[&zero[..], &[op(0x7a, 1, 0, 48, 1)]].concat()), (None, None));
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The L1 bridge vault of a SolanaSquared instance: deposits, batches settled on the certificate of its committee or its
//! stakers, and on this program's own run of them or its check of their proof where the vault names a
//! step ledger, exits, and the end of a vault whose committee is gone. Layouts and signed bytes are [`crate::bridge_vault`]'s.
use dsig_solana_accounts::{BAD, STATE, create_pda_funded, credit, rd_u32, rd_u64, wipe_close_and_refund};
pub(super) use crate::bridge_vault::CLAIM_DATA;
use crate::{
    bridge_vault::*,
    finality::{self, certified_at},
    claim_run::{Reader, Refused, dg},
    crossing::name_below,
    keccak::{Digest, SolKeccak256 as H},
    ledger_run::{self, CALL, Counters, Crossing, Dg, RUN_LEN, RUN_SEED, Run, VALUE, ZERO, carried},
    samasika::{EPOCH_SLOTS, MAX_SLOT_LEN, V_DENSITY, V_TIP, begin, density, slot_at, tip},
    sealed::SEALED,
    wind_out::{self, Escape, MAX_WAY, Way, Went},
};
use super::crossing::{brought, charge, paid_below};
use pinocchio::{
    AccountView, Address, ProgramResult,
    cpi::{Seed, Signer, invoke_signed},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{Sysvar, clock::Clock, instructions::{INSTRUCTIONS_ID, Instructions}},
};
use pinocchio_system::instructions::Transfer;

/// `Ed25519SigVerify111111111111111111111111111`.
const ED25519: Address = Address::new_from_array([
    3, 125, 70, 214, 124, 147, 251, 190, 18, 249, 66, 143, 131, 141, 64, 255, 5, 112, 116, 73, 39, 244, 138, 100, 252, 202,
    112, 68, 128, 0, 0, 0,
]);
/// `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`.
pub(super) const TOKEN: Address = Address::new_from_array([
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140,
    245, 133, 126, 255, 0, 169,
]);
pub(super) const DENIED: ProgramError = ProgramError::MissingRequiredSignature;
pub(super) const OVERFLOW: ProgramError = ProgramError::ArithmeticOverflow;

fn wr_u64(b: &mut [u8], at: usize, v: u64) {
    b[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

fn digest_at(b: &[u8], at: usize) -> Digest {
    b[at..at + 32].try_into().expect("32 bytes")
}

/// The vault's bytes, unless it is frozen.
pub(super) fn live(id: &Address, vault: &AccountView) -> Result<[u8; VAULT_LEN], ProgramError> {
    vault_of(id, vault).and_then(|v| if v[V_FROZEN] == 0 { Ok(v) } else { Err(STATE) })
}

/// The vault's bytes, of an account this program made.
pub(super) fn vault_of(id: &Address, vault: &AccountView) -> Result<[u8; VAULT_LEN], ProgramError> {
    if !vault.owned_by(id) {
        return Err(STATE);
    }
    let b = vault.try_borrow()?;
    match b.first_chunk::<VAULT_LEN>() {
        Some(v) if b.len() == VAULT_SPACE && &v[..8] == VAULT_SEED => Ok(*v),
        _ => Err(STATE),
    }
}

fn committee(vault: &AccountView, v: &[u8; VAULT_LEN]) -> Handoff {
    let body = v[V_COMMITTEE..V_STATE].try_into().expect("a committee");
    Handoff::from_body(*vault.address().as_array(), body)
}

pub(super) fn signs_with_vault(v: &[u8; VAULT_LEN], call: impl FnOnce(&[Signer]) -> ProgramResult) -> ProgramResult {
    let seeds = [
        Seed::from(VAULT_SEED.as_slice()),
        Seed::from(&v[V_AUTHORITY..V_NAMESPACE]),
        Seed::from(&v[V_NAMESPACE..V_BUMP]),
        Seed::from(&v[V_BUMP..V_BUMP + 1]),
    ];
    call(&[Signer::from(&seeds[..])])
}

/// The signatures of the transaction's Ed25519 instruction at `index`: each signer and message, all
/// carried in that instruction. The transaction fails unless the precompile accepted every one.
pub(super) fn signatures(sysvar: &AccountView, index: u8, mut each: impl FnMut(&Digest, &[u8]) -> ProgramResult) -> ProgramResult {
    if sysvar.address() != &INSTRUCTIONS_ID {
        return Err(DENIED);
    }
    let all = Instructions::try_from(sysvar)?;
    let ix = all.load_instruction_at(index as usize)?;
    if ix.get_program_id() != &ED25519 {
        return Err(DENIED);
    }
    let d = ix.get_instruction_data();
    let count = *d.first().ok_or(DENIED)? as usize;
    for i in 0..count {
        let o = d.get(2 + 14 * i..16 + 14 * i).ok_or(DENIED)?;
        let at = |k: usize| u16::from_le_bytes([o[2 * k], o[2 * k + 1]]) as usize;
        // Signature, key and message all come from this instruction.
        if [1, 3, 6].iter().any(|&k| at(k) != u16::MAX as usize) {
            return Err(DENIED);
        }
        let key: &Digest = d.get(at(2)..at(2) + 32).ok_or(DENIED)?.try_into().expect("32 bytes");
        each(key, d.get(at(4)..at(4) + at(5)).ok_or(DENIED)?)?;
    }
    Ok(())
}

/// A quorum of the roster `members` of `c` signed `message`.
fn certified(c: &Handoff, members: &[u8], sysvar: &AccountView, index: u8, message: &[u8]) -> ProgramResult {
    let n = c.committee_size as usize;
    if members.len() != 32 * n || members_root(&H, members) != c.members_root {
        return Err(DENIED);
    }
    let mut seen = 0u64;
    signatures(sysvar, index, |key, m| {
        if m != message {
            return Err(DENIED);
        }
        let i = members.as_chunks::<32>().0.iter().position(|k| k == key).ok_or(DENIED)?;
        seen |= 1 << i;
        Ok(())
    })?;
    if seen.count_ones() < c.quorum { Err(DENIED) } else { Ok(()) }
}

/// Accounts: authority (signer), vault, bond token account, system program.
#[inline(never)]
fn open(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [authority, vault, bond, system] = a else { return Err(BAD) };
    if data.len() != OPEN_DATA || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let (namespace, rest) = data.split_at(32);
    let (mint, rest) = rest.split_at(32);
    let (state, rest) = rest.split_at(50);
    let (body, rest) = rest.split_at(HANDOFF_BODY);
    let c = Handoff::from_body(*vault.address().as_array(), body.try_into().expect("a committee"));
    let (lease, unbond, least, wind) = (rd_u64(rest, 0), rd_u64(rest, 8), rd_u64(rest, 16), rd_u64(rest, 24));
    // A vault without a committee is its stakers'.
    if !(c.numbers_sound() || body == [0; HANDOFF_BODY]) || c.committee_size as usize > MAX_MEMBERS || c.epoch != 0 || lease == 0 || least == 0 {
        return Err(BAD);
    }
    let window = rd_u64(rest, 64);
    // Without a gap whoever sends more in one slot than a window of batches takes would stop them all (Lean `tooth_many_entries_stop_a_vault_without_gaps`).
    let gap = rd_u64(rest, 88 + MEMPOOL);
    if window == 0 || window > MAX_WIND_SLOTS || !(1..=window).contains(&gap) {
        return Err(BAD);
    }
    // To name when a vault may end without its committee is to say that its state is a step ledger's, the only one this program opens. A vault
    // that names its execution has one, and must end some day. Of one that names none, whoever opens it says so here, or it never ends.
    let sound = if wind == 0 { rest[32..64] == [0; 32] } else { lease.checked_add(wind).is_some_and(|n| n <= MAX_WIND_SLOTS) };
    if !sound {
        return Err(BAD);
    }
    let queue = rest[72..].first_chunk().ok_or(BAD)?;
    // The ledger's clock is L1's. It may begin later, so that the first epoch is drawn with those who staked until then.
    let (now, genesis, len) = (Clock::get()?.slot, rd_u64(rest, 72 + MEMPOOL), rd_u64(rest, 80 + MEMPOOL));
    let genesis = if genesis == 0 { now } else { genesis };
    // An account says behind whom a stake stood for four epochs, so what it may owe for that has to be known by then ([`finality::liable_until`]).
    if unbond >= EPOCH_SLOTS * len.min(MAX_SLOT_LEN) || !(1..=MAX_SLOT_LEN).contains(&len) || !(now..=now.saturating_add(MAX_WIND_SLOTS)).contains(&genesis) {
        return Err(BAD);
    }
    // A vault of entries alone settles on proofs, so it names what they are of.
    if Mempool::read(queue).is_none_or(|q| q.entries && rest[32..64] == [0; 32]) {
        return Err(BAD);
    }
    // The bond's account: of the mint, the vault's alone.
    {
        let t = bond.try_borrow()?;
        if !bond.owned_by(&TOKEN)
            || t.len() != 165
            || &t[..32] != mint
            || &t[32..64] != vault.address().as_ref()
            || t[72..76] != [0; 4]
            || t[108] != 1
            || t[129..133] != [0; 4]
        {
            return Err(STATE);
        }
    }
    let seeds: [&[u8]; 3] = [VAULT_SEED, authority.address().as_ref(), namespace];
    let bump = Address::find_program_address(&seeds, id).1;
    create_pda_funded(id, authority, vault, &seeds, VAULT_SPACE, VAULT_SPACE)?;
    let mut v = vault.try_borrow_mut()?;
    v[..8].copy_from_slice(VAULT_SEED);
    v[V_AUTHORITY..V_NAMESPACE].copy_from_slice(authority.address().as_ref());
    v[V_NAMESPACE..V_BUMP].copy_from_slice(namespace);
    v[V_BUMP] = bump;
    v[V_MINT..V_BOND_ACCOUNT].copy_from_slice(mint);
    v[V_BOND_ACCOUNT..V_COMMITTEE].copy_from_slice(bond.address().as_ref());
    v[V_COMMITTEE..V_STATE].copy_from_slice(body);
    v[V_STATE..V_LAST_BATCH].copy_from_slice(state);
    wr_u64(&mut v, V_LEASE_SLOTS, lease);
    wr_u64(&mut v, V_UNBOND_WINDOW, unbond);
    wr_u64(&mut v, V_WINDOW, window);
    wr_u64(&mut v, V_GAP, gap);
    wr_u64(&mut v, V_MIN_BOND, least);
    wr_u64(&mut v, V_WIND_SLOTS, wind);
    wr_u64(&mut v, V_SETTLED, genesis);
    wr_u64(&mut v, V_GENESIS, genesis);
    wr_u64(&mut v, V_SLOT_LEN, len);
    begin(&mut v);
    finality::begin(&mut v, &H);
    v[V_EXECUTION..V_WINDOW].copy_from_slice(&rest[32..64]);
    v[V_KEYS..VAULT_LEN].copy_from_slice(queue);
    Ok(())
}

/// Data: amount, the engine's account, and the address that gets it back should the vault be frozen before a batch takes it: without
/// one, the address the deposit is for. An account of a key has no holder at its address here. Accounts: payer (signer), vault, record, system program. A step ledger's
/// addresses are 32 bytes: a deposit to a longer one could never be taken in, and the ones behind it would wait.
#[inline(never)]
pub(super) fn deposit(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, record, system] = a else { return Err(BAD) };
    if !matches!(data.len(), 58 | 90) || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let (data, back) = data.split_at(58);
    let (amount, to): (u64, &Digest50) = (rd_u64(data, 0), data[8..].try_into().expect("50 bytes"));
    let back = if back.is_empty() { &to[..32] } else { back };
    let back = back.try_into().expect("32 bytes");
    enqueue(id, payer, vault, record, &Entry { amount, to, back, kind: VALUE, what: ZERO, message: &[] })?;
    Transfer { from: payer, to: vault, lamports: amount }.invoke()
}

/// What an entry of the queue is made of.
pub(super) struct Entry<'a> {
    pub amount: u64,
    pub to: &'a Digest50,
    pub back: &'a [u8; 32],
    pub kind: u64,
    /// The digest of what comes along ([`carried`]).
    pub what: Dg,
    /// The bytes of a call, kept in the record for whoever runs the ledger.
    pub message: &'a [u8],
}

/// Send a message into the ledger. Whoever signs this instruction signs the message, as the same address there: a program's address too, which
/// signs by invoking this. Data: lamports for the account that pays for the message, the address that has them back if the message is not
/// run, and the message. Accounts: payer (signer), vault, record, system program, then the message's signers in its order (signers).
///
/// The batch that takes the entry in runs the message or gives the lamports back (Lean `calls_answered`), and no batch settles after the vault's
/// window without taking it (`taken_or_returned`).
#[inline(never)]
fn post(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, record, system, signers @ ..] = a else { return Err(BAD) };
    if data.len() <= 40 || data.len() > 40 + MAX_MESSAGE || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let (amount, back, message) = (rd_u64(data, 0), data[8..40].try_into().expect("32 bytes"), &data[40..]);
    let by = message_signers(message).ok_or(BAD)?;
    if signers.len() != by.len() || signers.iter().zip(by).any(|(s, k)| !s.is_signer() || s.address().as_array() != k) {
        return Err(DENIED);
    }
    let mut to = [0; 50];
    to[..32].copy_from_slice(&by[0]);
    enqueue(id, payer, vault, record, &Entry { amount, to: &to, back, kind: CALL, what: message_salt(message), message })?;
    Transfer { from: payer, to: vault, lamports: amount }.invoke()
}

/// Record the vault's next entry, whose lamports the caller moves in: its number.
pub(super) fn enqueue(id: &Address, payer: &AccountView, vault: &mut AccountView, record: &mut AccountView, e: &Entry<'_>) -> Result<u64, ProgramError> {
    let Entry { amount, to, back, kind, what, message } = *e;
    let v = live(id, vault)?;
    // A step ledger has keys of 32 bytes. An entry for another could not be taken in, and nothing after it: it would stop the vault.
    let steps = v[V_EXECUTION..V_WINDOW] != [0; 32] || rd_u64(&v, V_WIND_SLOTS) != 0;
    if amount == 0 || (steps && to[32..] != [0; 18]) {
        return Err(BAD);
    }
    let index = rd_u64(&v, V_DEPOSITS);
    let sum = rd_u64(&v, V_DEPOSITED).checked_add(amount).ok_or(OVERFLOW)?;
    // Behind one that is sealed it waits, and has its link when its turn comes ([`crate::sealed::RESOLVE`]).
    let resolved = kind != SEALED && rd_u64(&v, V_RESOLVED) == index;
    let data = ledger_run::bytes(&if kind == SEALED { what } else { carried(&crate::claim_run::dg(back), &what) });
    let chain = if resolved { deposit_link(&H, &digest_at(&v, V_CHAIN), index, amount, to, kind, &data) } else { [0; 32] };
    let (at, len) = (index.to_le_bytes(), DEPOSIT_LEN + message.len());
    create_pda_funded(id, payer, record, &[DEPOSIT_SEED, vault.address().as_ref(), &at], len, len)?;
    let (from, next) = {
        let b = vault.try_borrow()?;
        counts(rd_u64(&b[..], V_GAP), rd_u64(&b[..], V_NEXT), Clock::get()?.slot)
    };
    {
        let mut r = record.try_borrow_mut()?;
        r[..8].copy_from_slice(DEPOSIT_SEED);
        r[D_INDEX..D_AMOUNT].copy_from_slice(&at);
        wr_u64(&mut r, D_AMOUNT, amount);
        r[D_TO..D_CHAIN].copy_from_slice(to);
        r[D_CHAIN..D_SUM].copy_from_slice(&chain);
        wr_u64(&mut r, D_SUM, sum);
        r[D_BACK..D_PAYER].copy_from_slice(back);
        r[D_PAYER..D_KIND].copy_from_slice(payer.address().as_ref());
        wr_u64(&mut r, D_KIND, kind);
        r[D_DATA..D_SLOT].copy_from_slice(&data);
        wr_u64(&mut r, D_SLOT, from);
        r[DEPOSIT_LEN..].copy_from_slice(message);
    }
    let mut v = vault.try_borrow_mut()?;
    wr_u64(&mut v, V_DEPOSITS, index + 1);
    wr_u64(&mut v, V_NEXT, next);
    if resolved {
        wr_u64(&mut v, V_RESOLVED, index + 1);
        v[V_CHAIN..V_DEPOSITED].copy_from_slice(&chain);
    }
    wr_u64(&mut v, V_DEPOSITED, sum);
    Ok(index)
}

/// The record of a deposit of this vault: its bytes, if its address says that it is.
pub(super) fn deposit_of(id: &Address, vault: &AccountView, record: &AccountView) -> Result<[u8; DEPOSIT_LEN], ProgramError> {
    if !record.owned_by(id) {
        return Err(STATE);
    }
    let r: [u8; DEPOSIT_LEN] = *record.try_borrow()?.first_chunk().ok_or(STATE)?;
    let own = Address::find_program_address(&[DEPOSIT_SEED, vault.address().as_ref(), &r[D_INDEX..D_AMOUNT]], id).0;
    if &r[..8] != DEPOSIT_SEED || record.address() != &own { Err(STATE) } else { Ok(r) }
}

/// Close the record of a deposit that a batch took in. The vault has its chain and its sum, a batch that settles reads only records
/// at or past the inbox, those are the ones a frozen vault pays back, and no deposit has its number again. Accounts: vault, record,
/// who paid for it.
#[inline(never)]
fn deposit_close(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [vault, record, payer] = a else { return Err(BAD) };
    let v = vault_of(id, vault)?;
    let r = deposit_of(id, vault, record)?;
    if rd_u64(&r, D_INDEX) >= rd_u64(&v, V_INBOX) || payer.address().as_ref() != &r[D_PAYER..D_KIND] {
        return Err(STATE);
    }
    wipe_close_and_refund(record, payer)
}

// --- Running a batch ---

fn run_of(id: &Address, run: &AccountView) -> Result<Run, ProgramError> {
    if !run.owned_by(id) {
        return Err(DENIED);
    }
    <&[u8; RUN_LEN]>::try_from(&run.try_borrow()?[..]).ok().and_then(Run::read).ok_or(DENIED)
}

fn save(run: &mut AccountView, r: &Run) -> ProgramResult {
    r.write((&mut run.try_borrow_mut()?[..]).try_into().map_err(|_| STATE)?);
    Ok(())
}

fn words<const N: usize>(b: &[u8]) -> [u64; N] {
    core::array::from_fn(|i| rd_u64(b, 8 * i))
}

/// Begin a run of the vault's next batch. Data: salt; the ledger's three roots, its vault's balance, fees,
/// slot and bond pool, which must be the vault's state. Accounts: payer (signer), vault, run, system
/// program.
#[inline(never)]
fn run_open(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, run, system] = a else { return Err(BAD) };
    if data.len() != 8 + 3 * 32 + 4 * 8 || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let v = vault_of(id, vault)?;
    let mut c = Counters::default();
    (c.acc, c.done, c.reg) = (words(&data[8..]), words(&data[40..]), words(&data[72..]));
    (c.vault, c.fees, c.slot, c.bond) = (rd_u64(data, 104), rd_u64(data, 112), rd_u64(data, 120), rd_u64(data, 128));
    c.inst = words(&v[V_EXECUTION..V_WINDOW]);
    (c.inbox, c.seq) = (rd_u64(&v, V_INBOX), rd_u64(&v, V_SEQ));
    let r = Run::new(*payer.address().as_array(), *vault.address().as_array(), digest_at(&v, V_INBOX_CHAIN), c);
    if r.c.inst == [0; 4] || ledger_run::wide(&r.c.pre)[..] != v[V_STATE..V_LAST_BATCH] {
        return Err(STATE);
    }
    let seeds: [&[u8]; 4] = [RUN_SEED, vault.address().as_ref(), payer.address().as_ref(), &data[..8]];
    create_pda_funded(id, payer, run, &seeds, RUN_LEN, RUN_LEN)?;
    save(run, &r)
}

/// Data: items. Accounts: the run's payer (signer), run.
#[inline(never)]
fn run_items(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, run] = a else { return Err(BAD) };
    let mut r = run_of(id, run)?;
    if !payer.is_signer() || payer.address().as_array() != &r.payer {
        return Err(DENIED);
    }
    r.items(&H, data).map_err(|e| ProgramError::Custom(e as u32))?;
    save(run, &r)
}

/// Accounts: the run's payer (signer), run.
#[inline(never)]
fn run_close(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [payer, run] = a else { return Err(BAD) };
    if !payer.is_signer() || payer.address().as_array() != &run_of(id, run)?.payer {
        return Err(DENIED);
    }
    wipe_close_and_refund(run, payer)
}

/// `run` is this program's of the vault's next batch, it is finished, and what it did is the header's.
/// Whoever made it, it is not used up: it is of this one step of the vault.
fn executed(id: &Address, v: &[u8; VAULT_LEN], h: &Header, run: &AccountView) -> Result<Paid, ProgramError> {
    if run.owned_by(id) && run.try_borrow()?.get(..8) == Some(&crate::semvm::machine::CHECK_MAGIC.to_le_bytes()[..]) {
        return proved(v, h, run, false);
    }
    let r = run_of(id, run)?;
    let c = &r.c;
    if r.vault != h.instance
        || c.seq != h.seq
        || !c.idle()
        || ledger_run::wide(&c.pre)[..] != v[V_STATE..V_LAST_BATCH]
        || ledger_run::wide(&c.root()) != h.post_state
        || (c.inbox, r.inbox_chain) != (h.inbox, h.inbox_chain)
        || (c.exits_total, r.exits_root(&H)) != (h.exits_total, h.exits_root)
    {
        return Err(DENIED);
    }
    Ok(Paid { by: r.payer, total: h.exits_total, root: h.exits_root })
}

/// What L1 found a settlement to pay, and who had it found: that key signed all the calls.
struct Paid {
    by: [u8; 32],
    total: u64,
    root: Digest,
}

/// `check` is of a proof, under a key the vault names, that the vault's next batch does what the header says; with `entries`, that it is of entries of the queue
/// alone. If the header is of a later batch, that it and those before it do, from the vault's state on, and then what all of them pay is the check's to say.
fn proved(v: &[u8; VAULT_LEN], h: &Header, check: &AccountView, entries: bool) -> Result<Paid, ProgramError> {
    use crate::semvm::{machine::c, settle::{digest, settled}};
    let d = check.try_borrow()?;
    let w = super::semvm::words(&d)?;
    let b = settled(w).ok_or(DENIED)?;
    if digest(&b.vault) != h.instance
        || (entries && b.entries != 1)
        || b.seq != rd_u64(v, V_SEQ)
        || ledger_run::wide(&b.pre)[..] != v[V_STATE..V_LAST_BATCH]
        || ledger_run::wide(&b.post) != h.post_state
        || (b.inbox, digest(&b.inbox_chain)) != (h.inbox, h.inbox_chain)
    {
        return Err(DENIED);
    }
    let paid = Paid { by: digest(&w[c::PAYER..c::KEY].try_into().expect("a key")), total: b.exits_total, root: b.exits_root(&H) };
    if h.seq == b.seq && (paid.total, paid.root) != (h.exits_total, h.exits_root) {
        return Err(DENIED);
    }
    Ok(paid)
}

/// Data: header; then the signatures' instruction and the roster, or in a vault of the stakers what the block's producer signed of it, with which the batch is what they
/// certified ([`finality::certified`]); and last, where the header is of a later batch than the vault's next, the digests of those before it, in order. Accounts: prover (signer), vault, batch
/// record, the record of the last entry taken (any account when the batch takes none), that of the first entry left behind (any account when none is),
/// instructions sysvar, system program; and the run of the batch, or the check of its proof, when the vault names a step ledger.
/// Whoever has these settles the batch: nobody has a turn that another waits for.
///
/// Batches after one another settle at once by one proof of all of them. The last one's header names those before it ([`trail`]), so whoever certified it certified
/// them, and each keeps its place among the settled ones. What they pay is in one record, at the number of the first.
#[inline(never)]
fn settle(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [prover, vault, batch, last, next, sysvar, system, run @ ..] = a else { return Err(BAD) };
    if data.len() < HEADER_BYTES || !prover.is_signer() || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let (head, rest) = data.split_at(HEADER_BYTES);
    let h = Header::from_bytes(head.try_into().expect("a header"));
    let v = live(id, vault)?;
    let c = committee(vault, &v);
    let (seq, taken) = (rd_u64(&v, V_SEQ), rd_u64(&v, V_INBOX));
    if &h.instance != vault.address().as_array()
        || h.epoch != c.epoch
        || h.seq < seq
        || h.seq - seq >= MOST_AT_ONCE as u64
        || h.inbox < taken
        || h.inbox > rd_u64(&v, V_RESOLVED)
    {
        return Err(STATE);
    }
    let (rest, between) = rest.len().checked_sub(32 * (h.seq - seq) as usize).and_then(|n| rest.split_at_checked(n)).ok_or(BAD)?;
    let between = between.as_chunks::<32>().0;
    if between.iter().fold(digest_at(&v, V_LAST_BATCH), |t, d| trail(&H, &t, d)) != h.trail || between.is_empty() && h.prev_state[..] != v[V_STATE..V_LAST_BATCH] {
        return Err(STATE);
    }
    let digest = h.digest(&H);
    let paid = if v[V_ENTRIES] == 1 {
        // Nobody's word: a proof that the batch is of entries alone, and of one at least. What it is of is on this chain, so it publishes nothing.
        let [check] = run else { return Err(BAD) };
        if !rest.is_empty() || !between.is_empty() || h.zoda != [0; 144] || !check.owned_by(id) {
            return Err(BAD);
        }
        proved(&v, &h, check, true)?
    } else {
        if of_stakers(&v) {
            let block = rest.try_into().map_err(|_| BAD)?;
            if certified_at(&vault.try_borrow()?, h.seq) != Some(finality::certified(&H, block, &digest)) {
                return Err(DENIED);
            }
        } else {
            let (&index, roster) = rest.split_first().ok_or(BAD)?;
            certified(&c, roster, sysvar, index, &cert_message(&digest))?;
        }
        match (v[V_EXECUTION..V_WINDOW] == [0; 32], run) {
            // Its committee's word is on what this one header says, and that is not what the others pay.
            (true, []) if between.is_empty() => Paid { by: *prover.address().as_array(), total: h.exits_total, root: h.exits_root },
            (false, [run]) => executed(id, &v, &h, run)?,
            _ => return Err(BAD),
        }
    };
    let now = Clock::get()?.slot;
    let least = {
        let b = vault.try_borrow()?;
        let before = tip(&b);
        if v[V_ENTRIES] == 1 {
            // No producer, no block.
            (h.tip == before).then_some(density(&b))
        } else if slot_at(rd_u64(&v, V_GENESIS), rd_u64(&v, V_SLOT_LEN), now).is_none_or(|n| h.tip.slot > n) {
            // A slot that is still to come would hold up every block before it.
            None
        } else {
            before.span(density(&b), &h.tip)
        }
    }
    .ok_or(STATE)?;
    // Nothing is left behind that has waited longer than the window, and than the keys of what was sealed before it may take. The slots of the queue only grow, so its first speaks for the rest.
    if h.inbox < rd_u64(&v, V_DEPOSITS) {
        let r = deposit_of(id, vault, next)?;
        if rd_u64(&r, D_INDEX) != h.inbox || now > rd_u64(&r, D_SLOT).saturating_add(rd_u64(&v, V_WINDOW)).saturating_add(rd_u64(&v, V_KEYS)) {
            return Err(STATE);
        }
    }
    // The deposits it took, and what that leaves it to pay.
    let sum = if h.inbox == taken {
        if h.inbox_chain[..] != v[V_INBOX_CHAIN..V_TAKEN] {
            return Err(STATE);
        }
        rd_u64(&v, V_TAKEN)
    } else {
        let r = last.try_borrow()?;
        // A record's own chain names the vault through every deposit before it only if the record is
        // the vault's: its address says so.
        let at = (h.inbox - 1).to_le_bytes();
        let own = Address::find_program_address(&[DEPOSIT_SEED, vault.address().as_ref(), &at], id).0;
        if last.address() != &own || !last.owned_by(id) || r.len() < DEPOSIT_LEN || r[D_CHAIN..D_SUM] != h.inbox_chain {
            return Err(STATE);
        }
        rd_u64(&r, D_SUM)
    };
    let exited = rd_u64(&v, V_EXITED).checked_add(paid.total).ok_or(OVERFLOW)?;
    if exited > sum {
        return Err(ProgramError::InsufficientFunds);
    }
    // Without exits there is nothing to claim.
    if paid.total != 0 {
        let at = seq.to_le_bytes();
        create_pda_funded(id, prover, batch, &[BATCH_SEED, vault.address().as_ref(), &at], BATCH_LEN, BATCH_LEN)?;
        let mut b = batch.try_borrow_mut()?;
        b[..8].copy_from_slice(BATCH_SEED);
        b[B_DIGEST..B_EXITS].copy_from_slice(&digest);
        b[B_EXITS..B_SETTLER].copy_from_slice(&paid.root);
        b[B_SETTLER..B_PAYER].copy_from_slice(&paid.by);
        b[B_PAYER..B_LEFT].copy_from_slice(prover.address().as_ref());
        wr_u64(&mut b, B_LEFT, paid.total);
    }
    let mut v = vault.try_borrow_mut()?;
    v[V_STATE..V_LAST_BATCH].copy_from_slice(&h.post_state);
    v[V_LAST_BATCH..V_SEQ].copy_from_slice(&trail(&H, &h.trail, &digest));
    for (n, d) in (seq..).zip(between.iter().chain([&digest])) {
        v[settled_at(n)..settled_at(n) + 32].copy_from_slice(d);
    }
    wr_u64(&mut v, V_SEQ, h.seq.checked_add(1).ok_or(OVERFLOW)?);
    wr_u64(&mut v, V_INBOX, h.inbox);
    v[V_INBOX_CHAIN..V_TAKEN].copy_from_slice(&h.inbox_chain);
    wr_u64(&mut v, V_TAKEN, sum);
    wr_u64(&mut v, V_EXITED, exited);
    v[V_TIP..V_DENSITY].copy_from_slice(&h.tip.to_bytes());
    v[V_DENSITY..V_DENSITY + 4].copy_from_slice(&least.to_le_bytes());
    wr_u64(&mut v, V_SETTLED, now);
    Ok(())
}

/// Pay an exit of lamports, or an entry given back. Data: [`CLAIM_DATA`]. Accounts: vault, batch record, whom the exit is paid to: the one it is addressed to, or
/// the batch's settler for an exit to [`SETTLER`]; and who paid for the record, which goes back to them with the last lamport claimed.
/// A call's lamports are paid as part of making it, so [`invoke`] alone has that done: its own signature is the fifth account.
#[inline(never)]
fn claim(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [vault, batch, recipient, payer, by @ ..] = a else { return Err(BAD) };
    if data.len() != CLAIM_DATA || recipient.address() == vault.address() || recipient.address() == batch.address() {
        return Err(BAD);
    }
    let may = match (rd_u64(data, 20), &*by) {
        // A departure given back is landed, not paid ([`crate::crossing::LAND`]).
        (VALUE | ledger_run::BACK, []) => !recipient.owned_by(id) || !recipient.try_borrow()?.starts_with(crate::crossing::SHELL_SEED),
        (CALL, [by]) => by.is_signer() && by.address() == &Address::find_program_address(&[INVOKER_SEED, vault.address().as_ref()], id).0,
        _ => false,
    };
    if !may {
        return Err(DENIED);
    }
    let to = *recipient.address().as_array();
    let (amount, left) = take_exit(id, vault, batch, payer, data, |b, is| [to, SETTLER].iter().any(|name| paid_to(b, name) == to && is(name)))?;
    vault.set_lamports(vault.lamports().checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?);
    credit(recipient, amount)?;
    if left == 0 { wipe_close_and_refund(batch, payer) } else { Ok(()) }
}

/// Mark one exit of a settled batch claimed: its lamports, which the caller moves out, and what the batch still has to pay. `may` is given
/// the batch's record and a test of whether the exit is addressed to a name.
pub(super) fn take_exit(
    id: &Address, vault: &mut AccountView, batch: &mut AccountView, payer: &AccountView, data: &[u8],
    may: impl FnOnce(&[u8; BATCH_LEN], &dyn Fn(&[u8; 32]) -> bool) -> bool,
) -> Result<(u64, u64), ProgramError> {
    let v = vault_of(id, vault)?;
    let (seq, index, amount) = (rd_u64(data, 0), rd_u32(data, 8), rd_u64(data, 12));
    let own = Address::find_program_address(&[BATCH_SEED, vault.address().as_ref(), &data[..8]], id).0;
    if batch.address() != &own || !batch.owned_by(id) || index as usize >= MAX_EXITS {
        return Err(STATE);
    }
    let mut path = [[0; 32]; EXIT_DEPTH];
    path.as_flattened_mut().copy_from_slice(&data[CLAIM_PATH..]);
    let claimed = rd_u64(&v, V_CLAIMED).checked_add(amount).ok_or(OVERFLOW)?;
    let left = {
        let mut b = batch.try_borrow_mut()?;
        let b: &mut [u8; BATCH_LEN] = (&mut *b).try_into().map_err(|_| STATE)?;
        let (byte, bit) = (B_CLAIMED + index as usize / 8, 1 << (index % 8));
        let is = |name: &[u8; 32]| {
            let leaf = exit_leaf(&H, vault.address().as_array(), seq, index, &Crossing { to: crate::claim_run::dg(name), n: amount, kind: rd_u64(data, 20), data: crate::claim_run::dg(&data[28..]) });
            exit_root_of_path(&H, leaf, index, &path)[..] == b[B_EXITS..B_SETTLER]
        };
        if !may(b, &is) || b[byte] & bit != 0 || payer.address().as_ref() != &b[B_PAYER..B_LEFT] {
            return Err(STATE);
        }
        b[byte] |= bit;
        let left = rd_u64(b, B_LEFT).checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
        wr_u64(b, B_LEFT, left);
        left
    };
    // Exits come out of what batches were let pay, never out of deposits no batch took yet.
    if claimed > rd_u64(&v, V_EXITED) {
        return Err(ProgramError::InsufficientFunds);
    }
    wr_u64(&mut vault.try_borrow_mut()?, V_CLAIMED, claimed);
    Ok((amount, left))
}

/// The address that signs a [`CLAIM`] of a call, which is [`INVOKE`]'s alone to send.
const INVOKER_SEED: &[u8; 8] = b"SSQINVOK";

/// Make the call that an exit is, once. Its lamports are paid to whom it names, and then the program is invoked, signed for the account of the
/// ledger that asked by the address `[CALLER_SEED, vault, from]`. Whoever sends this pays for its compute; when the program refuses, nothing
/// has happened and the exit waits. Data: a claim's, the account that asked, the call ([`Call::read`]). Accounts: a claim's four, the address of
/// [`INVOKER_SEED`], this program, the program called, then the call's accounts in its order.
#[inline(never)]
fn invoke(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (claimed, rest) = data.split_at_checked(CLAIM_DATA).ok_or(BAD)?;
    let (from, bytes) = rest.split_first_chunk::<32>().ok_or(BAD)?;
    let call = Call::read(bytes).ok_or(BAD)?;
    let [vault, batch, to, payer, invoker, this, program, accounts @ ..] = &*a else { return Err(BAD) };
    let what = ledger_run::bytes(&call_digest(from, bytes));
    let n = call.accounts().len();
    if rd_u64(claimed, 20) != CALL || claimed[28..60] != what || this.address() != id || program.address().as_array() != call.program || accounts.len() != n {
        return Err(BAD);
    }
    // The lamports move in an instruction of their own, so that the program called finds them moved.
    let of_vault: [&[u8]; 2] = [INVOKER_SEED, vault.address().as_ref()];
    let bump = [Address::find_program_address(&of_vault, id).1];
    let seeds = [Seed::from(of_vault[0]), Seed::from(of_vault[1]), Seed::from(&bump)];
    let mut paid = [0; 1 + CLAIM_DATA];
    paid[0] = CLAIM;
    paid[1..].copy_from_slice(claimed);
    let ix = InstructionView {
        program_id: id,
        accounts: &[
            InstructionAccount::writable(vault.address()),
            InstructionAccount::writable(batch.address()),
            InstructionAccount::writable(to.address()),
            InstructionAccount::writable(payer.address()),
            InstructionAccount::readonly_signer(invoker.address()),
        ],
        data: &paid,
    };
    invoke_signed(&ix, &[vault, batch, to, payer, invoker], &[Signer::from(&seeds[..])])?;

    let of_from: [&[u8]; 3] = [CALLER_SEED, vault.address().as_ref(), from];
    let (caller, bump) = Address::find_program_address(&of_from, id);
    let bump = [bump];
    let seeds = [Seed::from(of_from[0]), Seed::from(of_from[1]), Seed::from(of_from[2]), Seed::from(&bump)];
    let mut metas = [const { core::mem::MaybeUninit::<InstructionAccount>::uninit() }; MAX_CALL_ACCOUNTS];
    for ((m, (key, written)), given) in metas.iter_mut().zip(call.accounts()).zip(accounts) {
        if given.address().as_array() != key {
            return Err(BAD);
        }
        m.write(InstructionAccount::new(given.address(), written, given.address() == &caller));
    }
    // SAFETY: the first `n` were written, and `Call::read` bounds `n` by their number.
    let metas = unsafe { core::slice::from_raw_parts(metas.as_ptr().cast::<InstructionAccount>(), n) };
    let mut say = [0; MAX_CALL_DATA + ORIGIN];
    let mut len = call.data.len();
    say[..len].copy_from_slice(call.data);
    if call.told {
        say[len..len + ORIGIN].copy_from_slice(&origin(rd_u64(claimed, 0), rd_u32(claimed, 8), rd_u64(claimed, 12), from));
        len += ORIGIN;
    }
    let ix = InstructionView { program_id: program.address(), accounts: metas, data: &say[..len] };
    pinocchio::cpi::invoke_signed_with_bounds::<MAX_CALL_ACCOUNTS, _>(&ix, accounts, &[Signer::from(&seeds[..])])
}

/// Say what the settled ledger has, by a path under its root, as return data: how many batches are settled, then for data that begins with 0 the
/// six blocks of an account's record ([`wind_out::account`]; Lean `read_true`), or with 1 the salt of a message that ran ([`wind_out::ran`];
/// `ran_true`). Accounts: vault.
#[inline(never)]
fn read(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [vault] = a else { return Err(BAD) };
    let v = vault_of(id, vault)?;
    let (&what, rest) = data.split_first().ok_or(BAD)?;
    let (state, inbox, mut r) = (&v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), Reader(rest));
    let refused = |e: Refused| ProgramError::Custom(e as u32);
    let mut say = [0; 8 + 6 * 32];
    say[..8].copy_from_slice(&v[V_SEQ..V_DEPOSITS]);
    let mut n = 8;
    let mut tell = |b: &Dg| {
        say[n..n + 32].copy_from_slice(&ledger_run::bytes(b));
        n += 32;
    };
    match what {
        0 => wind_out::account(state, inbox, &mut r).map_err(refused)?.iter().for_each(&mut tell),
        1 => tell(&wind_out::ran(state, inbox, &mut r).map_err(refused)?),
        _ => return Err(BAD),
    }
    if !r.0.is_empty() {
        return Err(BAD);
    }
    pinocchio::cpi::set_return_data(&say[..n]);
    Ok(())
}

/// Data: the next committee's body, the signatures' instruction, the present roster. Accounts:
/// vault, instructions sysvar.
#[inline(never)]
fn hand_off(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [vault, sysvar] = a else { return Err(BAD) };
    if data.len() <= HANDOFF_BODY {
        return Err(BAD);
    }
    let (body, rest) = data.split_at(HANDOFF_BODY);
    let v = live(id, vault)?;
    let c = committee(vault, &v);
    let next = Handoff::from_body(c.instance, body.try_into().expect("a committee"));
    if !c.followed_by(&H, &next, &digest_at(&v, V_LAST_BATCH)) || next.committee_size as usize > MAX_MEMBERS {
        return Err(STATE);
    }
    certified(&c, &rest[1..], sysvar, rest[0], &next.to_bytes())?;
    vault.try_borrow_mut()?[V_COMMITTEE..V_STATE].copy_from_slice(body);
    Ok(())
}

// --- The end of a vault ---

/// Freeze a vault no batch of which settled in time. Accounts: vault.
#[inline(never)]
fn wind_out(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [vault] = a else { return Err(BAD) };
    let v = live(id, vault)?;
    if !abandoned(rd_u64(&v, V_SETTLED), rd_u64(&v, V_LEASE_SLOTS), rd_u64(&v, V_WIND_SLOTS), Clock::get()?.slot) {
        return Err(STATE);
    }
    vault.try_borrow_mut()?[V_FROZEN] = 1;
    Ok(())
}

pub(super) fn frozen(id: &Address, vault: &AccountView) -> Result<[u8; VAULT_LEN], ProgramError> {
    vault_of(id, vault).and_then(|v| if v[V_FROZEN] == 1 { Ok(v) } else { Err(STATE) })
}

/// No two of these are one account: in an honest call who pays, the vault and its records never are.
fn apart(l: &[&AccountView]) -> bool {
    l.iter().enumerate().all(|(i, x)| l[..i].iter().all(|y| x.address() != y.address()))
}

/// Pay `amount` more of the `most` lamports the vault has for what the counter at `at` counts.
fn pay(vault: &mut AccountView, to: &mut AccountView, v: &[u8; VAULT_LEN], at: usize, amount: u64, most: u64) -> ProgramResult {
    draw(vault, v, at, amount, most)?;
    credit(to, amount)
}

/// Take them out of the vault, for the caller to give.
pub(super) fn draw(vault: &mut AccountView, v: &[u8; VAULT_LEN], at: usize, amount: u64, most: u64) -> ProgramResult {
    let paid = rd_u64(v, at).checked_add(amount).ok_or(OVERFLOW)?;
    if paid > most {
        return Err(ProgramError::InsufficientFunds);
    }
    wr_u64(&mut vault.try_borrow_mut()?, at, paid);
    vault.set_lamports(vault.lamports().checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?);
    Ok(())
}

/// Give a deposit no batch took back; the record goes, and a frozen vault makes no other. Accounts: vault, the record, whom the record
/// names, who paid for the record.
#[inline(never)]
fn reclaim(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [vault, record, to, payer] = a else { return Err(BAD) };
    let v = frozen(id, vault)?;
    let r = deposit_of(id, vault, record)?;
    if rd_u64(&r, D_INDEX) < rd_u64(&v, V_INBOX) || to.address().as_ref() != &r[D_BACK..D_PAYER] || payer.address().as_ref() != &r[D_PAYER..D_KIND] {
        return Err(STATE);
    }
    let amount = rd_u64(&r, D_AMOUNT);
    if to.address() == vault.address() || rd_u64(&r, D_KIND) == ledger_run::ACCOUNT {
        return Err(BAD);
    }
    let most = rd_u64(&v, V_DEPOSITED).checked_sub(rd_u64(&v, V_TAKEN)).ok_or(OVERFLOW)?;
    pay(vault, to, &v, V_RECLAIMED, amount, most)?;
    wipe_close_and_refund(record, payer)
}

/// Begin to read a one-time signature ([`wind_out::consent`]). Data: salt; the account's key in the ledger, its verifier key, and where
/// its lamports go; the salt of the signature; the generation of the verifier key, which the signature is good for alone; and, of an account of a ledger below,
/// the addresses that lead to that ledger from the vault's, which the holder then signs for. Accounts: payer (signer), vault, the run, system program. The signature is added with [`RUN_ITEMS`].
#[inline(never)]
fn escape_consent(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, run, system] = a else { return Err(BAD) };
    if data.len() < 120 || data.len() > 120 + 32 * MAX_WAY || data.len() % 32 != 120 % 32 || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    frozen(id, vault)?;
    let vault = vault.address().as_array();
    let name = data[120..].chunks_exact(32).fold(*vault, |of, i| name_below(&dg(&of), i.try_into().expect("32 bytes")));
    let m = wind_out::consent(&name, &words(&data[8..]), &digest_at(data, 72));
    let seeds: [&[u8]; 4] = [RUN_SEED, vault, payer.address().as_ref(), &data[..8]];
    create_pda_funded(id, payer, run, &seeds, RUN_LEN, RUN_LEN)?;
    let word = |at: usize| data[at..].first_chunk().map(|b| u64::from_le_bytes(*b)).ok_or(BAD);
    save(run, &Run::consent(*payer.address().as_array(), *vault, m, words(&data[40..]), word(104)?, word(112)?))
}

/// Mark the place of a Solana account of the last settled state of the vault `of` left, in the record of the places around it, for the first time.
pub(super) fn leave_place(id: &Address, payer: &AccountView, of: &[u8; 32], paid: &mut AccountView, place: u32) -> ProgramResult {
    let chunk = (place >> ESCAPE_BITS).to_le_bytes();
    let seeds: [&[u8]; 3] = [ESCAPE_SEED, of, &chunk];
    if paid.owned_by(id) {
        if paid.address() != &Address::find_program_address(&seeds, id).0 {
            return Err(STATE);
        }
    } else {
        create_pda_funded(id, payer, paid, &seeds, ESCAPE_LEN, ESCAPE_LEN)?;
        paid.try_borrow_mut()?[..8].copy_from_slice(ESCAPE_SEED);
    }
    let mut b = paid.try_borrow_mut()?;
    let i = (place & ((1 << ESCAPE_BITS) - 1)) as usize;
    if b[8 + i / 8] >> (i % 8) & 1 == 1 {
        return Err(STATE);
    }
    b[8 + i / 8] |= 1 << (i % 8);
    Ok(())
}

/// What left the account of a key at `place` since the freeze, by its record; nothing where there is none.
pub(super) fn went(id: &Address, vault: &AccountView, record: &AccountView, place: u32) -> Result<Went, ProgramError> {
    if !record.owned_by(id) {
        return Ok(Went::default());
    }
    if record.address() != &Address::find_program_address(&[WENT_SEED, vault.address().as_ref(), &place.to_le_bytes()], id).0 {
        return Err(STATE);
    }
    let b = record.try_borrow()?;
    let b: &[u8; WENT_LEN] = (&b[..]).try_into().map_err(|_| STATE)?;
    if &b[..8] != WENT_SEED {
        return Err(STATE);
    }
    Ok(Went::read(b[8..].try_into().expect("a record")))
}

/// Write it, in the record that [`went`] read, which is made when there is none.
pub(super) fn has_gone(id: &Address, payer: &AccountView, vault: &AccountView, record: &mut AccountView, place: u32, after: &Went) -> ProgramResult {
    if !record.owned_by(id) {
        create_pda_funded(id, payer, record, &[WENT_SEED, vault.address().as_ref(), &place.to_le_bytes()], WENT_LEN, WENT_LEN)?;
        record.try_borrow_mut()?[..8].copy_from_slice(WENT_SEED);
    }
    record.try_borrow_mut()?[8..].copy_from_slice(&after.bytes());
    Ok(())
}

/// One leg of a book's account by a finished check of its proof (Lean `Moves.leave`): it pays what the leg releases, and the next one goes on from there. Data:
/// [`Escape::leaves`]'s. `shown`: the check, whoever's it is.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn leave(
    id: &Address, payer: &AccountView, vault: &mut AccountView, record: &mut AccountView, to: &mut AccountView, shown: &mut [AccountView], v: &[u8; VAULT_LEN],
    e: &Escape, data: &[u8],
) -> ProgramResult {
    let [check] = shown else { return Err(BAD) };
    if !check.owned_by(id) || check.address() == to.address() {
        return Err(BAD);
    }
    let (at, home, before) = (*vault.address().as_array(), *to.address().as_array(), went(id, vault, record, e.place)?);
    let (lamports, after) = {
        let c = check.try_borrow()?;
        e.leaves(&at, &home, before, rd_u64(v, V_SETTLED), Clock::get()?.slot, data, super::semvm::words(&c)?).map_err(|e| ProgramError::Custom(e as u32))?
    };
    has_gone(id, payer, vault, record, e.place, &after)?;
    let most = rd_u64(v, V_TAKEN).checked_sub(rd_u64(v, V_EXITED)).ok_or(OVERFLOW)?;
    pay(vault, to, v, V_ESCAPED, lamports, most)
}

/// How many lamports `to` may have of the account `e`, of which `paid` left before, by what the call shows for its kind (Lean `Takes`): nothing for a Solana account, which is
/// paid at its own address; the run that read a one-time signature; or the instructions sysvar, with the index of the signature's instruction and what [`Escape::asks`] reads
/// in `data`. `name` is what a holder signs for: the vault's address, or the name of the instance that the account is of.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn takes(id: &Address, vault: &AccountView, name: &[u8; 32], e: &Escape, to: &AccountView, paid: u64, shown: &[AccountView], data: &[u8]) -> Result<u64, ProgramError> {
    let refused = |e: Refused| ProgramError::Custom(e as u32);
    let home = to.address().as_array();
    let (may, lamports) = match (e.by, shown, data) {
        // An account that is away has its address in the bridge's hands: it is landed with its data ([`crate::crossing::ESCAPE`]).
        (wind_out::SELF, [], []) if to.owned_by(id) => return Err(DENIED),
        (wind_out::SELF, [], []) => (home == crate::claim_run::bytes(&e.key), e.rest(paid).map_err(refused)?),
        (wind_out::ONE_TIME, [run], []) => {
            let m = wind_out::consent(name, &e.key, home);
            (run_of(id, run)?.consents(vault.address().as_array(), &m, &e.vk), e.rest(paid).map_err(refused)?)
        }
        (wind_out::SIGNER | wind_out::OWNER | wind_out::RUNS | wind_out::TREASURY, [sysvar], [index, rest @ ..]) => {
            let asked = e.asks(name, home, paid, rest).map_err(refused)?;
            let mut ok = false;
            signatures(sysvar, *index, |k, said| {
                ok |= said == asked.message && asked.of(&e.vk, k);
                Ok(())
            })?;
            (ok, asked.lamports)
        }
        _ => return Err(BAD),
    };
    if may { Ok(lamports) } else { Err(DENIED) }
}

/// Pay out of an account of the last settled state: all that is left of its lamports, or what one update of a treasury releases. Data:
/// [`Escape::read`]'s; for an Ed25519 key the index of the signature's instruction, then what [`Escape::asks`] reads. Accounts: payer
/// (signer), vault, the record of the places paid or, of an account of a key, of what left it ([`Went`]), the recipient, system program; and the run that read a one-time
/// signature, or the instructions sysvar, or for a book's account what [`leave`] reads.
#[inline(never)]
fn escape(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, paid, to, system, shown @ ..] = a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID || !apart(&[&*payer, &*vault, &*paid]) || [&*vault, &*paid].iter().any(|x| x.address() == to.address()) {
        return Err(BAD);
    }
    let v = frozen(id, vault)?;
    let refused = |e: Refused| ProgramError::Custom(e as u32);
    let mut r = Reader(data);
    let e = Escape::read(&v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), &mut r).map_err(refused)?;
    if e.by == wind_out::PROVED {
        return leave(id, payer, vault, paid, to, shown, &v, &e, r.0);
    }
    let at = *vault.address().as_array();
    let before = if e.by == wind_out::SELF { Went::default() } else { went(id, vault, paid, e.place)? };
    if before.paid == e.lamports {
        return Err(STATE);
    }
    let lamports = takes(id, vault, &at, &e, to, before.paid, shown, r.0)?;
    if e.by == wind_out::SELF {
        if payer.address() == system.address() {
            return Err(BAD);
        }
        leave_place(id, payer, &at, paid, e.place)?;
    } else {
        has_gone(id, payer, vault, paid, e.place, &before.less(lamports, e.lamports).map_err(refused)?)?;
    }
    // The state's accounts are paid out of what batches took in and did not pay: never out of an exit or a deposit no batch took.
    let most = rd_u64(&v, V_TAKEN).checked_sub(rd_u64(&v, V_EXITED)).ok_or(OVERFLOW)?;
    pay(vault, to, &v, V_ESCAPED, lamports, most)
}

/// Pay what waits at the address of an account of a key that was not made, as [`escape`] would pay the account (Lean `Takes.unmade`): the data and accounts are at
/// [`crate::bridge_vault::ESCAPE_UNMADE`]. The record there looks like a Solana account's, so its place is marked where [`ESCAPE`] marks those: what one paid, the other does not.
/// What a treasury's update leaves there is for its next one, and is counted as an account's is.
#[inline(never)]
fn escape_unmade(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, places, record, to, system, shown @ ..] = a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID || !apart(&[&*payer, &*vault, &*places, &*record]) || [&*vault, &*places, &*record].iter().any(|x| x.address() == to.address()) {
        return Err(BAD);
    }
    let v = frozen(id, vault)?;
    let refused = |e: Refused| ProgramError::Custom(e as u32);
    let mut r = Reader(data);
    let e = Escape::unmade(&v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), &mut r).map_err(refused)?;
    let at = *vault.address().as_array();
    let before = went(id, vault, record, e.place)?;
    if before.paid == e.lamports {
        return Err(STATE);
    }
    let lamports = takes(id, vault, &at, &e, to, before.paid, shown, r.0)?;
    let after = before.less(lamports, e.lamports).map_err(refused)?;
    // Whoever gives another account for the record finds the place marked.
    if before.paid == 0 {
        leave_place(id, payer, &at, places, e.place)?;
    }
    if before.paid != 0 || after.paid != e.lamports {
        has_gone(id, payer, vault, record, e.place, &after)?;
    }
    let most = rd_u64(&v, V_TAKEN).checked_sub(rd_u64(&v, V_EXITED)).ok_or(OVERFLOW)?;
    pay(vault, to, &v, V_ESCAPED, lamports, most)
}

/// Pay an account of a ledger below the vault's, at any depth to [`MAX_WAY`] (Lean `LedgersOut.Goes.below`), by what [`escape`] asks of its kind, where a holder signs for the ledger it is in. What it is paid is
/// charged to it and to every ledger that it lies in, none of which has to pay more than is held for it. A Solana account there is paid only when it was made there ([`Way::account`]): one that came down goes home
/// with its data ([`crate::crossing::ESCAPE`]). Data, in the instruction or in an account ([`brought`]): how many ledgers it lies in below the vault's (one byte), [`Way::instance`]'s and [`Way::down`]'s for each, [`Way::account`]'s,
/// and what [`escape`] has after the opening. Accounts: payer (signer), vault, the recipient, system program, the account that has what is not in the instruction; the record of what left the first of the ledgers
/// ([`Went`]), those of the others and of the account itself ([`crate::crossing::PORT_SEED`]); and the run that read a one-time signature, or the instructions sysvar.
#[inline(never)]
fn escape_below(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, to, system, from, rest @ ..] = a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID || !apart(&[&*payer, &*vault]) || to.address() == vault.address() {
        return Err(BAD);
    }
    let v = frozen(id, vault)?;
    let refused = |e: Refused| ProgramError::Custom(e as u32);
    let mut names = [[0; 32]; MAX_WAY + 1];
    let mut most = [0; MAX_WAY + 1];
    let (n, place, before, lamports) = {
        let from = from.try_borrow()?;
        let mut r = Reader(brought(&mut Reader(data), &from)?);
        let n = r.u8().map_err(refused)? as usize;
        if !(1..=MAX_WAY).contains(&n) || rest.len() <= n {
            return Err(BAD);
        }
        let mut way = Way::of(vault.address().as_array(), &v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX)).map_err(refused)?;
        let (mut place, mut before) = (0, Went::default());
        for i in 0..n {
            let inst = way.instance(&mut r).map_err(refused)?;
            let mut left = Went::default();
            if i == 0 {
                left = went(id, vault, &rest[0], inst.place())?;
                (place, before) = (inst.place(), left);
            }
            way = way.down(&inst, &left, &mut r).map_err(refused)?;
            (names[i], most[i]) = (way.name, inst.port);
        }
        let e = way.account(&mut r).map_err(refused)?;
        names[n] = name_below(&dg(&way.name), crate::claim_run::bytes(&e.key));
        most[n] = e.lamports;
        let paid = paid_below(id, vault, &rest[n], &names[n])?;
        if paid >= e.lamports {
            return Err(STATE);
        }
        (n, place, before, takes(id, vault, &way.name, &e, to, paid, &rest[n + 1..], r.0)?)
    };
    if rest[..=n].iter().any(|x| x.address() == to.address()) {
        return Err(BAD);
    }
    // Out of a ledger comes no more than is held for it: by this way, by its key's and by the accounts that go home, together. The proofs of the first do not go on from here.
    let mut after = before.less(lamports, most[0]).map_err(|_| ProgramError::InsufficientFunds)?;
    after.shown = after.shown.wrapping_add(1);
    has_gone(id, payer, vault, &mut rest[0], place, &after)?;
    for i in 1..=n {
        charge(id, payer, vault, &mut rest[i], &names[i], lamports, most[i])?;
    }
    let left = rd_u64(&v, V_TAKEN).checked_sub(rd_u64(&v, V_EXITED)).ok_or(OVERFLOW)?;
    pay(vault, to, &v, V_ESCAPED, lamports, left)
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        OPEN => open(id, a, data),
        DEPOSIT => deposit(id, a, data),
        SETTLE => settle(id, a, data),
        CLAIM => claim(id, a, data),
        POST => post(id, a, data),
        INVOKE => invoke(id, a, data),
        READ => read(id, a, data),
        HANDOFF => hand_off(id, a, data),
        RUN_OPEN => run_open(id, a, data),
        RUN_ITEMS => run_items(id, a, data),
        RUN_CLOSE if data.is_empty() => run_close(id, a),
        WIND_OUT if data.is_empty() => wind_out(id, a),
        RECLAIM if data.is_empty() => reclaim(id, a),
        DEPOSIT_CLOSE if data.is_empty() => deposit_close(id, a),
        ESCAPE => escape(id, a, data),
        ESCAPE_CONSENT => escape_consent(id, a, data),
        ESCAPE_BELOW => escape_below(id, a, data),
        ESCAPE_UNMADE => escape_unmade(id, a, data),
        _ => Err(BAD),
    }
}
